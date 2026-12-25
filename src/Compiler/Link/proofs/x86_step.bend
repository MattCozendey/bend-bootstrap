# Link: X86 single-instruction simulation (all 29 opcodes + all 20 plain instrs)
# ==============================================================================
#
# Proves lockstep simulation against Ex.Wasm.step for:
# 1. Arithmetic & Wasm bridge lemmas (ge_s flags, 64-bit & 32-bit shifts, div/rem,
#    OpOk/StoreLocalOk/StoreRegOk/MemStoreOk/GrowInstrOk lifters, CodeSpan pure split).
# 2. step.one_op: all 29 Em.Opcode constructors (27 continuing + unreachable + return).
# 3. step.one_plain: all 21 plain Em.Instr constructors (op, i64, mask, i32, ctor,
#    kind, lab, ref, get, set, tee, reg, reg_set, load, store, load8, store8, grow,
#    flat_load, flat_store, flat_grow).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/shared/num/int.bend as WmI
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ./nums.bend as Nu
import ./low.bend as Lo
import ./slots.bend as Sl
import ./valid.bend as Va
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In
import ./x86_ctrl.bend as Ct
import ./x86_world.bend as Wd

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 1. Core helpers, bridge lemmas & result types
# ---------------------------------------------------------------------------

def env.p0(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, p0, _, _, _, _, _, _, _, _, _}: p0

def env.p1(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, _, p1, _, _, _, _, _, _, _, _}: p1

def env.calls(e: Mc.Env) -> List<&2, Nat>:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, calls, _, _, _}: calls

def env.batch(e: Mc.Env) -> Maybe<&2, Word(64n)>:
  match e:
    case Mc.Env{_, _, _, _, batch, _, _, _, _, _, _, _, _, _, _}: batch

def env.nxt(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, _, _, nxt, _, _, _, _, _, _, _}: nxt

def env.stdin(e: Mc.Env) -> Bs():
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, stdin, _, _}: stdin

def env.stdout(e: Mc.Env) -> Bs():
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, stdout, _}: stdout

def env.mode(e: Mc.Env) -> XE.Mode:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, mode}: mode

# CodeSpan split for Xe.Pure.bytes(f, r)
def code_span.pure(f: Ob.Out -> Ob.Out, pf: Xe.Pure(f), +r: Bs(),
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  hc: Mc.CodeSpan(Xe.Pure.bytes(f, r), bss, lo, hi, m0, va)) ->
  K.P2(Mc.CodeSpan(Xe.pure.bs(f, pf), bss, lo, hi, m0, va),
       Mc.CodeSpan(r, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(f, pf)))))):
  (+bs, hf) = pf
  +o1: Ob.Out = f(Xe.Out.empty())
  Op.code_span.app(Xe.Out.bytes(o1, Xe.No.rows(), r), bs, r, Xe.step.bytes(Xe.Out.empty(), o1, bs, Xe.No.rows(), r, hf(Xe.Out.empty(), Unit{})), bss, lo, hi, m0, va, hc)

def code_span.pure.fst(f: Ob.Out -> Ob.Out, pf: Xe.Pure(f), +r: Bs(),
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  hc: Mc.CodeSpan(Xe.Pure.bytes(f, r), bss, lo, hi, m0, va)) ->
  Mc.CodeSpan(Xe.pure.bs(f, pf), bss, lo, hi, m0, va):
  (+bs, hf) = pf
  K.p2.fst(Mc.CodeSpan(bs, bss, lo, hi, m0, va),
           Mc.CodeSpan(r, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), bs)))),
           code_span.pure(f, (bs, hf), r, bss, lo, hi, m0, va, hc))

def code_span.pure.snd(f: Ob.Out -> Ob.Out, pf: Xe.Pure(f), +r: Bs(),
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  hc: Mc.CodeSpan(Xe.Pure.bytes(f, r), bss, lo, hi, m0, va)) ->
  Mc.CodeSpan(r, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(f, pf))))):
  (+bs, hf) = pf
  K.p2.snd(Mc.CodeSpan(bs, bss, lo, hi, m0, va),
           Mc.CodeSpan(r, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), bs)))),
           code_span.pure(f, (bs, hf), r, bss, lo, hi, m0, va, hc))

# Arithmetic: U32.is_le(1, U32.inc(x)) when x < 4294967294, so SlotAddr(rbp, m+1) <= SlotAddr(rbp, 1)
def u32.le_one_of_inc(+m: U32, hm: {U32.is_lt(m, 4294967294) == True{} : Bool}) ->
  {U32.is_le(1, U32.inc(m)) == True{} : Bool}:
  +hm2 = Q.lt.trans(m, 4294967294, 4294967295, hm, {==})
  +es = In.u32.inc.to_nat(m, hm2)
  +h1: {Nat.is_le(1n, U32.to_nat(U32.inc(m))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.inc(m)), 1n+U32.to_nat(m), es) : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(U32.to_nat(m)))
  In.u32.le_one_of_nat(U32.inc(m), h1)

def slot_addr.m1_le_1(+rbp: Word(64n), +m: U32,
  hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hm: {U32.is_lt(m, 4294967294) == True{} : Bool}) ->
  {XW.U64.le_u(Iv.SlotAddr(rbp, U32.inc(m)), Iv.SlotAddr(rbp, 1)) == True{} : Bool}:
  Op.slot_addr.le_of_ge(rbp, 1, U32.inc(m), hhi, u32.le_one_of_inc(m, hm))

def call_mem.of_below_m1(+x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +m: U32,
  hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  hb: Op.BelowEq(x0, x1, Iv.SlotAddr(rbp, U32.inc(m)))) ->
  Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbp, 1)):
  Wd.call_mem.widen(x0, x1, Iv.SlotAddr(rbp, U32.inc(m)), Iv.SlotAddr(rbp, 1),
    slot_addr.m1_le_1(rbp, m, hhi, hm), Wd.call_mem.of_below(x0, x1, Iv.SlotAddr(rbp, U32.inc(m)), hb))

# SpillsFit & SlotOk helpers from peak0 < 2^31
def u32.inc.le_to_lt(+d: U32, +peak0: U32,
  hd: {U32.is_lt(d, 4294967295) == True{} : Bool},
  hle: {U32.is_le(U32.inc(d), peak0) == True{} : Bool}) ->
  {U32.is_lt(d, peak0) == True{} : Bool}:
  Op.u32.lt_le_lt(d, U32.inc(d), peak0, Op.u32.lt_inc(d, hd), hle)

def nat.sub.le_self(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n++pa 0n: K.le.refl(1n+pa)
    case 1n++pa 1n++pb: K.le.succ(Nat.sub(pa, pb), pa, nat.sub.le_self(pa, pb))

def u32.sub.le_self(+d: U32, +k: U32, hle: {U32.is_le(k, d) == True{} : Bool}) ->
  {U32.is_le(U32.sub(d, k), d) == True{} : Bool}:
  +hle_n: {Nat.is_le(U32.to_nat(k), U32.to_nat(d)) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(k, d) : {_ == True{} : Bool}; hle)
  %Equal.sym(Bool, U32.is_le(U32.sub(d, k), d), Nat.is_le(U32.to_nat(U32.sub(d, k)), U32.to_nat(d)), Wd.u32.le.to_nat_eq(U32.sub(d, k), d)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.sub(d, k)), Nat.sub(U32.to_nat(d), U32.to_nat(k)), Op.u32.sub.to_nat(d, k, hle_n)) : {Nat.is_le(_, U32.to_nat(d)) == True{} : Bool}
  nat.sub.le_self(U32.to_nat(d), U32.to_nat(k))

def u32.sub1.to_nat(+d: U32, +n: Nat, hd: {U32.to_nat(d) == 1n+n : Nat}) ->
  {U32.to_nat(U32.sub(d, 1)) == n : Nat}:
  K.p2.fst({U32.to_nat(U32.sub(d, 1)) == n : Nat}, K.P2({U32.from_nat(n) == U32.sub(d, 1) : U32}, {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool}),
    Op.u32.sub1.nat(d, n, hd))

def u32.sub1.lt(+d: U32, +n: Nat, hd: {U32.to_nat(d) == 1n+n : Nat}) ->
  {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool}:
  K.p2.snd({U32.from_nat(n) == U32.sub(d, 1) : U32}, {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool},
    K.p2.snd({U32.to_nat(U32.sub(d, 1)) == n : Nat}, K.P2({U32.from_nat(n) == U32.sub(d, 1) : U32}, {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool}),
      Op.u32.sub1.nat(d, n, hd)))

def u32.sub2.to_nat(+d: U32, +n: Nat, +hd: {U32.to_nat(d) == 2n+n : Nat}) ->
  {U32.to_nat(U32.sub(d, 2)) == n : Nat}:
  +h2: {Nat.is_le(2n, U32.to_nat(d)) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(d), 2n+n, hd) : {Nat.is_le(2n, _) == True{} : Bool}; K.le.of_zero(n))
  Equal.trans(Nat, U32.to_nat(U32.sub(d, 2)), Nat.sub(U32.to_nat(d), 2n), n,
    Op.u32.sub.to_nat(d, 2, h2),
    Equal.trans(Nat, Nat.sub(U32.to_nat(d), 2n), Nat.sub(2n+n, 2n), n,
      Equal.cong(Nat, Nat, z => Nat.sub(z, 2n), U32.to_nat(d), 2n+n, hd),
      K.sub.zero(n)))

def u32.sub2.le(+d: U32, +n: Nat, hd: {U32.to_nat(d) == 2n+n : Nat}) ->
  {U32.is_le(U32.sub(d, 2), d) == True{} : Bool}:
  +h2: {Nat.is_le(2n, U32.to_nat(d)) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(d), 2n+n, hd) : {Nat.is_le(2n, _) == True{} : Bool}; K.le.of_zero(n))
  u32.sub.le_self(d, 2, (%Equal.sym(Bool, U32.is_le(2, d), Nat.is_le(2n, U32.to_nat(d)), Wd.u32.le.to_nat_eq(2, d)) : {_ == True{} : Bool}; h2))

def u32.sub3.le(+d: U32, +n: Nat, hd: {U32.to_nat(d) == 3n+n : Nat}) ->
  {U32.is_le(U32.sub(d, 3), d) == True{} : Bool}:
  +h3: {Nat.is_le(3n, U32.to_nat(d)) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(d), 3n+n, hd) : {Nat.is_le(3n, _) == True{} : Bool}; K.le.of_zero(n))
  u32.sub.le_self(d, 3, (%Equal.sym(Bool, U32.is_le(3, d), Nat.is_le(3n, U32.to_nat(d)), Wd.u32.le.to_nat_eq(3, d)) : {_ == True{} : Bool}; h3))

def slot_ok.of_lt(+m: U32, +peak0: U32, +d: U32,
  hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hd_lt: {U32.is_lt(d, peak0) == True{} : Bool},
  hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool}) ->
  Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, d):
  +hd_inc_le: {U32.is_le(U32.inc(d), peak0) == True{} : Bool} = Op.u32.inc.le_of_lt(d, peak0, hd_lt)
  Op.spills_fit.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), d,
    Op.u32.lt_inc(d, Q.lt.trans(d, peak0, 4294967295, hd_lt, Q.lt.trans(peak0, 2147483648, 4294967295, hpk_lt, {==}))),
    Wd.spills_fit.of_le(m, peak0, U32.inc(d), hnc, hlt, hd_inc_le))

def slot_ok.of_sub1(+m: U32, +peak0: U32, +d: U32, +n: Nat,
  hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  hd_le: {U32.is_le(d, peak0) == True{} : Bool},
  hd_len: {U32.to_nat(d) == 1n+n : Nat}) ->
  Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)):
  Op.spills_fit.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, U32.sub(d, 1),
    u32.sub1.lt(d, n, hd_len), Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_le))

# Bridge 1: Signed >= (ge_s) — XW.Cond.holds(Cond.ge{}, Flags.sub(64n, a, b, sub(a,b))) == WmI.Int.is_ge_s(64n, a, b)
def xor.top1(b: Bool) -> {Word.xor(1n, WCon{b, WNil{}}, WCon{True{}, WNil{}}) == WCon{Bool.not(b), WNil{}} : Word(1n)}:
  match b:
    case True{}: {==}
    case False{}: {==}

def xor.zero(n: Nat, w: Word(n)) -> {Word.xor(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.xor(p, t, Word.zero(p)), t, xor.zero(p, t))
    case 1n+p WCon{True{}, t}: Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.xor(p, t, Word.zero(p)), t, xor.zero(p, t))

def bool.not.not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def word.top.w64() -> {Sd.Word.top(64n) == W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}}) : Word(64n)}:
  {==}

def xor.cat(n: Nat, +m: Nat, a1: Word(n), b1: Word(n), +a2: Word(m), +b2: Word(m)) ->
  {Word.xor(Nat.add(n, m), W.cat(n, m, a1, a2), W.cat(n, m, b1, b2)) == W.cat(n, m, Word.xor(n, a1, b1), Word.xor(m, a2, b2)) : Word(Nat.add(n, m))}:
  match n a1 b1:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{x, ta} WCon{y, tb}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{Bool.xor(x, y), z},
        Word.xor(Nat.add(p, m), W.cat(p, m, ta, a2), W.cat(p, m, tb, b2)),
        W.cat(p, m, Word.xor(p, ta, tb), Word.xor(m, a2, b2)),
        xor.cat(p, m, ta, tb, a2, b2))

def msb_go.cat(n: Nat, b: Bool, a: Word(n), +s: Bool) -> {Sd.Word.msb.go(Nat.add(n, 1n), b, W.cat(n, 1n, a, WCon{s, WNil{}})) == s : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{c, t}: msb_go.cat(p, c, t, s)

def msb.cat(n: Nat, a: Word(n), +s: Bool) -> {Sd.Word.msb(Nat.add(n, 1n), W.cat(n, 1n, a, WCon{s, WNil{}})) == s : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, t}: msb_go.cat(p, b, t, s)

def over.true_is_ge(c: Cmp) -> {W.over(c, True{}) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def sub_out.is_ge(+n: Nat, +a: Word(n), +b: Word(n)) -> {W.out(n, a, b, True{}, True{}) == Cmp.is_ge(Word.cmp(n, a, b)) : Bool}:
  Equal.trans(Bool, W.out(n, a, b, True{}, True{}), W.over(Word.cmp(n, a, b), True{}), Cmp.is_ge(Word.cmp(n, a, b)),
    W.out.cmp(n, a, b, True{}), over.true_is_ge(Word.cmp(n, a, b)))

def adc1.sub(sa: Bool, sb: Bool, cout: Bool) ->
  {Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, cout) == WCon{Bool.xor(Bool.xor(sa, Bool.not(sb)), cout), WNil{}} : Word(1n)}:
  match sa sb cout:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def bit_eq.self(b: Bool) -> {XW.Bit.eq(b, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bit_eq.not_self(b: Bool) -> {XW.Bit.eq(b, Bool.not(b)) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bit_eq.false_r(b: Bool) -> {XW.Bit.eq(b, False{}) == Bool.not(b) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.xor_false_r(b: Bool) -> {Bool.xor(b, False{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.xor_true_r(b: Bool) -> {Bool.xor(b, True{}) == Bool.not(b) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cond.ge.sub.cases(+la: Word(63n), +lb: Word(63n), sa: Bool, sb: Bool, +cout: Bool,
  +ec: {cout == W.out(63n, la, lb, True{}, True{}) : Bool}) ->
  {XW.Bit.eq(Bool.xor(Bool.xor(sa, Bool.not(sb)), cout),
     Bool.and(Bool.xor(sa, sb), Bool.xor(Bool.xor(Bool.xor(sa, Bool.not(sb)), cout), sa))) ==
   Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool}:
  match sa sb:
    case False{} False{}:
      Equal.trans(Bool, XW.Bit.eq(Bool.not(cout), False{}), Bool.not(Bool.not(cout)), Cmp.is_ge(Word.cmp(63n, la, lb)),
        bit_eq.false_r(Bool.not(cout)),
        Equal.trans(Bool, Bool.not(Bool.not(cout)), cout, Cmp.is_ge(Word.cmp(63n, la, lb)), bool.not.not(cout), Equal.trans(Bool, cout, W.out(63n, la, lb, True{}, True{}), Cmp.is_ge(Word.cmp(63n, la, lb)), ec, sub_out.is_ge(63n, la, lb))))
    case True{} True{}:
      Equal.trans(Bool, XW.Bit.eq(Bool.not(cout), False{}), Bool.not(Bool.not(cout)), Cmp.is_ge(Word.cmp(63n, la, lb)),
        bit_eq.false_r(Bool.not(cout)),
        Equal.trans(Bool, Bool.not(Bool.not(cout)), cout, Cmp.is_ge(Word.cmp(63n, la, lb)), bool.not.not(cout), Equal.trans(Bool, cout, W.out(63n, la, lb, True{}, True{}), Cmp.is_ge(Word.cmp(63n, la, lb)), ec, sub_out.is_ge(63n, la, lb))))
    case False{} True{}:
      %Equal.sym(Bool, Bool.xor(cout, False{}), cout, bool.xor_false_r(cout)) : {XW.Bit.eq(cout, _) == True{} : Bool}
      bit_eq.self(cout)
    case True{} False{}:
      %Equal.sym(Bool, Bool.xor(cout, True{}), Bool.not(cout), bool.xor_true_r(cout)) : {XW.Bit.eq(cout, _) == False{} : Bool}
      bit_eq.not_self(cout)

def cond.ge.sub.go(+la: Word(63n), +lb: Word(63n), +sa: Bool, +sb: Bool) ->
  {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, W.cat(63n, 1n, la, WCon{sa, WNil{}}), W.cat(63n, 1n, lb, WCon{sb, WNil{}}),
    Word.sub(64n, W.cat(63n, 1n, la, WCon{sa, WNil{}}), W.cat(63n, 1n, lb, WCon{sb, WNil{}})))) ==
   WmI.Int.is_ge_s(64n, W.cat(63n, 1n, la, WCon{sa, WNil{}}), W.cat(63n, 1n, lb, WCon{sb, WNil{}})) : Bool}:
  +wa = W.cat(63n, 1n, la, WCon{sa, WNil{}})
  +wb = W.cat(63n, 1n, lb, WCon{sb, WNil{}})
  +cout = W.out(63n, la, lb, True{}, True{})
  +sr_bit = Bool.xor(Bool.xor(sa, Bool.not(sb)), cout)
  +esub: {Word.sub(64n, wa, wb) == W.cat(63n, 1n, Word.sub(63n, la, lb), WCon{sr_bit, WNil{}}) : Word(64n)} =
    Equal.trans(Word(64n), Word.sub(64n, wa, wb),
      W.cat(63n, 1n, Word.sub(63n, la, lb), Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, cout)),
      W.cat(63n, 1n, Word.sub(63n, la, lb), WCon{sr_bit, WNil{}}),
      W.adc.cat(63n, 1n, la, lb, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, True{}),
      Equal.cong(Word(1n), Word(64n), z => W.cat(63n, 1n, Word.sub(63n, la, lb), z),
        Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, cout), WCon{sr_bit, WNil{}}, adc1.sub(sa, sb, cout)))
  +emsb_a = msb.cat(63n, la, sa)
  +emsb_b = msb.cat(63n, lb, sb)
  +emsb_r: {Sd.Word.msb(64n, Word.sub(64n, wa, wb)) == sr_bit : Bool} =
    Equal.trans(Bool, Sd.Word.msb(64n, Word.sub(64n, wa, wb)), Sd.Word.msb(64n, W.cat(63n, 1n, Word.sub(63n, la, lb), WCon{sr_bit, WNil{}})), sr_bit,
      Equal.cong(Word(64n), Bool, z => Sd.Word.msb(64n, z), Word.sub(64n, wa, wb), W.cat(63n, 1n, Word.sub(63n, la, lb), WCon{sr_bit, WNil{}}), esub),
      msb.cat(63n, Word.sub(63n, la, lb), sr_bit))
  +exor_a: {Word.xor(64n, wa, Sd.Word.top(64n)) == W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}) : Word(64n)} =
    (%Equal.sym(Word(64n), Sd.Word.top(64n), W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}}), word.top.w64()) :
      {Word.xor(64n, wa, _) == W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}) : Word(64n)};
     Equal.trans(Word(64n), Word.xor(64n, wa, W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}})),
       W.cat(63n, 1n, Word.xor(63n, la, Word.zero(63n)), Word.xor(1n, WCon{sa, WNil{}}, WCon{True{}, WNil{}})),
       W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}),
       xor.cat(63n, 1n, la, Word.zero(63n), WCon{sa, WNil{}}, WCon{True{}, WNil{}}),
       Equal.trans(Word(64n),
         W.cat(63n, 1n, Word.xor(63n, la, Word.zero(63n)), Word.xor(1n, WCon{sa, WNil{}}, WCon{True{}, WNil{}})),
         W.cat(63n, 1n, la, Word.xor(1n, WCon{sa, WNil{}}, WCon{True{}, WNil{}})),
         W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}),
         Equal.cong(Word(63n), Word(64n), z => W.cat(63n, 1n, z, Word.xor(1n, WCon{sa, WNil{}}, WCon{True{}, WNil{}})), Word.xor(63n, la, Word.zero(63n)), la, xor.zero(63n, la)),
         Equal.cong(Word(1n), Word(64n), z => W.cat(63n, 1n, la, z), Word.xor(1n, WCon{sa, WNil{}}, WCon{True{}, WNil{}}), WCon{Bool.not(sa), WNil{}}, xor.top1(sa)))))
  +exor_b: {Word.xor(64n, wb, Sd.Word.top(64n)) == W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}}) : Word(64n)} =
    (%Equal.sym(Word(64n), Sd.Word.top(64n), W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}}), word.top.w64()) :
      {Word.xor(64n, wb, _) == W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}}) : Word(64n)};
     Equal.trans(Word(64n), Word.xor(64n, wb, W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}})),
       W.cat(63n, 1n, Word.xor(63n, lb, Word.zero(63n)), Word.xor(1n, WCon{sb, WNil{}}, WCon{True{}, WNil{}})),
       W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}}),
       xor.cat(63n, 1n, lb, Word.zero(63n), WCon{sb, WNil{}}, WCon{True{}, WNil{}}),
       Equal.trans(Word(64n),
         W.cat(63n, 1n, Word.xor(63n, lb, Word.zero(63n)), Word.xor(1n, WCon{sb, WNil{}}, WCon{True{}, WNil{}})),
         W.cat(63n, 1n, lb, Word.xor(1n, WCon{sb, WNil{}}, WCon{True{}, WNil{}})),
         W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}}),
         Equal.cong(Word(63n), Word(64n), z => W.cat(63n, 1n, z, Word.xor(1n, WCon{sb, WNil{}}, WCon{True{}, WNil{}})), Word.xor(63n, lb, Word.zero(63n)), lb, xor.zero(63n, lb)),
         Equal.cong(Word(1n), Word(64n), z => W.cat(63n, 1n, lb, z), Word.xor(1n, WCon{sb, WNil{}}, WCon{True{}, WNil{}}), WCon{Bool.not(sb), WNil{}}, xor.top1(sb)))))
  +erhs: {WmI.Int.is_ge_s(64n, wa, wb) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool} =
    (%Equal.sym(Word(64n), Word.xor(64n, wa, Sd.Word.top(64n)), W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}), exor_a) :
      {Cmp.is_ge(Word.cmp(64n, _, Word.xor(64n, wb, Sd.Word.top(64n)))) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool};
     %Equal.sym(Word(64n), Word.xor(64n, wb, Sd.Word.top(64n)), W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}}), exor_b) :
      {Cmp.is_ge(Word.cmp(64n, W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}), _)) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool};
     Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, W.cat(63n, 1n, la, WCon{Bool.not(sa), WNil{}}), W.cat(63n, 1n, lb, WCon{Bool.not(sb), WNil{}})),
       W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb)),
       W.cmp.cat(63n, 1n, la, lb, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}})))
  %Equal.sym(Bool, WmI.Int.is_ge_s(64n, wa, wb), Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))), erhs) :
    {XW.Bit.eq(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), Bool.and(Bool.xor(Sd.Word.msb(64n, wa), Sd.Word.msb(64n, wb)), Bool.xor(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), Sd.Word.msb(64n, wa)))) == _ : Bool}
  %Equal.sym(Bool, Sd.Word.msb(64n, wa), sa, emsb_a) :
    {XW.Bit.eq(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), Bool.and(Bool.xor(_, Sd.Word.msb(64n, wb)), Bool.xor(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), _))) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool}
  %Equal.sym(Bool, Sd.Word.msb(64n, wb), sb, emsb_b) :
    {XW.Bit.eq(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), Bool.and(Bool.xor(sa, _), Bool.xor(Sd.Word.msb(64n, Word.sub(64n, wa, wb)), sa))) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool}
  %Equal.sym(Bool, Sd.Word.msb(64n, Word.sub(64n, wa, wb)), sr_bit, emsb_r) :
    {XW.Bit.eq(_, Bool.and(Bool.xor(sa, sb), Bool.xor(_, sa))) == Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, la, lb))) : Bool}
  cond.ge.sub.cases(la, lb, sa, sb, cout, {==})

def cond.ge.sub.split(+la: Word(63n), +lb: Word(63n), ha: Word(1n), hb: Word(1n)) ->
  {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, W.cat(63n, 1n, la, ha), W.cat(63n, 1n, lb, hb),
     Word.sub(64n, W.cat(63n, 1n, la, ha), W.cat(63n, 1n, lb, hb)))) ==
   WmI.Int.is_ge_s(64n, W.cat(63n, 1n, la, ha), W.cat(63n, 1n, lb, hb)) : Bool}:
  match ha hb:
    case WCon{sa, WNil{}} WCon{sb, WNil{}}: cond.ge.sub.go(la, lb, sa, sb)

def cond.ge.sub(+wa: Word(64n), +wb: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == WmI.Int.is_ge_s(64n, wa, wb) : Bool}:
  +la = Sd.Word.low(63n, 1n, wa)
  +ha = Sd.Word.high(63n, 1n, wa)
  +lb = Sd.Word.low(63n, 1n, wb)
  +hb = Sd.Word.high(63n, 1n, wb)
  %W.cat.eta(63n, 1n, wa) : {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, _, wb, Word.sub(64n, _, wb))) == WmI.Int.is_ge_s(64n, _, wb) : Bool}
  %W.cat.eta(63n, 1n, wb) : {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, W.cat(63n, 1n, la, ha), _, Word.sub(64n, W.cat(63n, 1n, la, ha), _))) == WmI.Int.is_ge_s(64n, W.cat(63n, 1n, la, ha), _) : Bool}
  cond.ge.sub.split(la, lb, ha, hb)

def word.sub.self(n: Nat, a: Word(n)) -> {Word.sub(n, a, a) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.sub(p, t, t), Word.zero(p), word.sub.self(p, t))
    case 1n+p WCon{True{}, t}: Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.sub(p, t, t), Word.zero(p), word.sub.self(p, t))

def cond.e.sub64.go(z: Bool, c: Bool, +wa: Word(64n), +wb: Word(64n),
  ez: {Sd.Word.is_zero(64n, Word.sub(64n, wa, wb)) == z : Bool},
  ec: {Cmp.is_eq(Word.cmp(64n, wa, wb)) == c : Bool}) -> {z == c : Bool}:
  match z c ez ec:
    case True{} True{} _ _: {==}
    case False{} False{} _ _: {==}
    case True{} False{} h1 h2:
      +e0: {Word.sub(64n, wa, wb) == Word.zero(64n) : Word(64n)} =
        X.cmp.eq(64n, Word.sub(64n, wa, wb), Word.zero(64n), X.is_eq.cmp(Word.cmp(64n, Word.sub(64n, wa, wb), Word.zero(64n)), h1))
      +eab: {wa == wb : Word(64n)} =
        Equal.trans(Word(64n), wa, Word.adc(64n, Word.sub(64n, wa, wb), wb, False{}, False{}), wb,
          Equal.sym(Word(64n), Word.adc(64n, Word.sub(64n, wa, wb), wb, False{}, False{}), wa, N.sub.add(64n, wa, wb, True{})),
          (%Equal.sym(Word(64n), Word.sub(64n, wa, wb), Word.zero(64n), e0) : {Word.adc(64n, _, wb, False{}, False{}) == wb : Word(64n)}; N.zero.add(64n, wb)))
      +ht: {Cmp.is_eq(Word.cmp(64n, wa, wb)) == True{} : Bool} =
        (%Equal.sym(Word(64n), wa, wb, eab) : {Cmp.is_eq(Word.cmp(64n, _, wb)) == True{} : Bool}; X.u64.eq.refl(wb))
      Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp(64n, wa, wb)), False{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, wa, wb)), True{}, ht), h2)
    case False{} True{} h1 h2:
      +eab: {wa == wb : Word(64n)} = X.u64.eq.sound(wa, wb, h2)
      +h0: {Word.sub(64n, wa, wb) == Word.zero(64n) : Word(64n)} =
        (%Equal.sym(Word(64n), wa, wb, eab) : {Word.sub(64n, _, wb) == Word.zero(64n) : Word(64n)}; word.sub.self(64n, wb))
      +ht: {Sd.Word.is_zero(64n, Word.sub(64n, wa, wb)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.sub(64n, wa, wb), Word.zero(64n), h0) : {Sd.Word.is_zero(64n, _) == True{} : Bool}; {==})
      Equal.trans(Bool, False{}, Sd.Word.is_zero(64n, Word.sub(64n, wa, wb)), True{}, Equal.sym(Bool, Sd.Word.is_zero(64n, Word.sub(64n, wa, wb)), False{}, h1), ht)

def cond.e.sub64(+wa: Word(64n), +wb: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == Cmp.is_eq(Word.cmp(64n, wa, wb)) : Bool}:
  cond.e.sub64.go(Sd.Word.is_zero(64n, Word.sub(64n, wa, wb)), Cmp.is_eq(Word.cmp(64n, wa, wb)), wa, wb, {==}, {==})

def cond.ae.sub64(+wa: Word(64n), +wb: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == Cmp.is_ge(Word.cmp(64n, wa, wb)) : Bool}:
  X.not.lt.is_ge(Word.cmp(64n, wa, wb))

# Bridge 2: 64-bit shifts — Word.to_nat(6n, low(6,58,wb)) == WmI.Int.mod_width(64n, wb)
def pow2(n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+p: Nat.double(pow2(p))

def nat.double.add(a: Nat) -> {Nat.double(a) == Nat.add(a, a) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {1n+1n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, x => 1n+1n+x, Nat.double(p), Nat.add(p, p), nat.double.add(p))

def nat.double.dist(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+1n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), nat.double.dist(p, b))

def nat.lt.add_lr(a: Nat, b: Nat, +c: Nat, +d: Nat,
  h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(c, d) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b h1:
    case 0n 1n++pb _:
      K.le.lt(c, 1n+Nat.add(pb, d), K.le.succ(1n+c, Nat.add(pb, d), K.le.trans(1n+c, d, Nat.add(pb, d), K.lt.le(c, d, h2),
        (%K.add.comm(d, pb) : {Nat.is_le(d, _) == True{} : Bool}; K.le.add(d, pb)))))
    case 1n+pa 1n+pb h: nat.lt.add_lr(pa, pb, c, d, h, h2)
    case _ 0n h: K.lt.zero({Nat.is_lt(Nat.add(a, c), Nat.add(0n, d)) == True{} : Bool}, a, h)

def nat.le.double(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b h:
    case 0n _ _: K.le.of_zero(Nat.double(b))
    case 1n+pa 1n+pb h1: nat.le.double(pa, pb, h1)
    case 1n+_ 0n h1: K.ff({Nat.is_le(Nat.double(a), 0n) == True{} : Bool}, h1)

def nat.lt.double(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  K.P2({Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool},
       {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}):
  +h2: {Nat.is_lt(Nat.add(a, a), Nat.add(b, b)) == True{} : Bool} = nat.lt.add_lr(a, b, a, b, h, h)
  +hd: {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), nat.double.add(a)) : {Nat.is_lt(_, Nat.double(b)) == True{} : Bool};
     %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), nat.double.add(b)) : {Nat.is_lt(Nat.add(a, a), _) == True{} : Bool}; h2)
  +h1: {Nat.is_le(Nat.double(1n+a), Nat.double(b)) == True{} : Bool} = nat.le.double(1n+a, b, K.lt.le(a, b, h))
  (hd, K.le.lt(1n+Nat.double(a), Nat.double(b), h1))

def word.to_nat.lt_pow2(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), pow2(n)) == True{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      K.p2.fst({Nat.is_lt(Nat.double(Word.to_nat(p, t)), pow2(1n+p)) == True{} : Bool},
               {Nat.is_lt(1n+Nat.double(Word.to_nat(p, t)), pow2(1n+p)) == True{} : Bool},
               nat.lt.double(Word.to_nat(p, t), pow2(p), word.to_nat.lt_pow2(p, t)))
    case 1n++p WCon{True{}, +t}:
      K.p2.snd({Nat.is_lt(Nat.double(Word.to_nat(p, t)), pow2(1n+p)) == True{} : Bool},
               {Nat.is_lt(1n+Nat.double(Word.to_nat(p, t)), pow2(1n+p)) == True{} : Bool},
               nat.lt.double(Word.to_nat(p, t), pow2(p), word.to_nat.lt_pow2(p, t)))

def to_nat.cat_bit(n: Nat, a: Word(n), b: Bool) ->
  {Word.to_nat(Nat.add(n, 1n), W.cat(n, 1n, a, WCon{b, WNil{}})) ==
   Bool.pick(Nat, b, Nat.add(Word.to_nat(n, a), pow2(n)), Word.to_nat(n, a)) : Nat}:
  match n a b:
    case 0n WNil{} False{}: {==}
    case 0n WNil{} True{}: {==}
    case 1n++p WCon{False{}, +t} False{}:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{False{}, WNil{}})),
        Word.to_nat(p, t), to_nat.cat_bit(p, t, False{}))
    case 1n++p WCon{True{}, +t} False{}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{False{}, WNil{}})),
        Word.to_nat(p, t), to_nat.cat_bit(p, t, False{}))
    case 1n++p WCon{False{}, +t} True{}:
      Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))),
        Nat.double(Nat.add(Word.to_nat(p, t), pow2(p))),
        Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(pow2(p))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}})),
          Nat.add(Word.to_nat(p, t), pow2(p)), to_nat.cat_bit(p, t, True{})),
        nat.double.dist(Word.to_nat(p, t), pow2(p)))
    case 1n++p WCon{True{}, +t} True{}:
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))),
        1n+Nat.double(Nat.add(Word.to_nat(p, t), pow2(p))),
        1n+Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(pow2(p))),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}})),
          Nat.add(Word.to_nat(p, t), pow2(p)), to_nat.cat_bit(p, t, True{})),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(Word.to_nat(p, t), pow2(p))),
          Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(pow2(p))), nat.double.dist(Word.to_nat(p, t), pow2(p))))

def nat.lt.not_ge(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match a b h:
    case 0n 1n+_ _: {==}
    case 1n+pa 1n+pb h1: nat.lt.not_ge(pa, pb, h1)
    case _ 0n h1: K.lt.zero({Nat.is_ge(a, 0n) == False{} : Bool}, a, h1)

def nat.le.to_ge(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_ge(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+pa 1n+pb h1: nat.le.to_ge(pa, pb, h1)
    case 1n+_ 0n h1: K.ff({Nat.is_ge(0n, a) == True{} : Bool}, h1)

def nat.ge.to_le(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b h:
    case _ 0n _: {==}
    case 1n+pa 1n+pb h1: nat.ge.to_le(pa, pb, h1)
    case 0n 1n+_ h1: K.ff({Nat.is_le(b, 0n) == True{} : Bool}, h1)

def nat.ge.add_r(+v: Nat, +k: Nat) -> {Nat.is_ge(Nat.add(v, k), k) == True{} : Bool}:
  %K.add.comm(k, v) : {Nat.is_ge(_, k) == True{} : Bool}
  nat.le.to_ge(k, Nat.add(k, v), K.le.add(k, v))

def nat.sub.add_r(+v: Nat, +k: Nat) -> {Nat.sub(Nat.add(v, k), k) == v : Nat}:
  %K.add.comm(k, v) : {Nat.sub(_, k) == v : Nat}
  K.sub.add(k, v)

def nat.lt.add_cancel_r(+a: Nat, +b: Nat, c: Nat, h: {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match c h:
    case 0n h0:
      %K.add.zero(a) : {Nat.is_lt(_, b) == True{} : Bool}
      %K.add.zero(b) : {Nat.is_lt(Nat.add(a, 0n), _) == True{} : Bool}
      h0
    case 1n++pc h1:
      +hs: {Nat.is_lt(1n+Nat.add(a, pc), 1n+Nat.add(b, pc)) == True{} : Bool} =
        (%K.add.succ(a, pc) : {Nat.is_lt(_, 1n+Nat.add(b, pc)) == True{} : Bool};
         %K.add.succ(b, pc) : {Nat.is_lt(Nat.add(a, 1n+pc), _) == True{} : Bool}; h1)
      nat.lt.add_cancel_r(a, b, pc, hs)

def nat.ge.not_lt(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b h:
    case 0n 1n+_ _: {==}
    case 1n+pa 1n+pb h1: nat.ge.not_lt(pa, pb, h1)
    case _ 0n h1: K.ft({Nat.is_lt(a, 0n) == True{} : Bool}, h1)

def mod64_step.lt.go(b: Bool, +v: Nat, eb: {Nat.is_ge(v, 64n) == b : Bool}, hlt: {Nat.is_lt(v, 128n) == True{} : Bool}) ->
  {Nat.is_lt(Bool.pick(Nat, b, Nat.sub(v, 64n), v), 64n) == True{} : Bool}:
  match b eb:
    case True{} ege:
      +e1: {Nat.add(Nat.sub(v, 64n), 64n) == v : Nat} =
        (%K.add.comm(64n, Nat.sub(v, 64n)) : {_ == v : Nat}; K.le.sub(64n, v, nat.ge.to_le(v, 64n, ege)))
      nat.lt.add_cancel_r(Nat.sub(v, 64n), 64n, 64n,
        (%Equal.sym(Nat, Nat.add(Nat.sub(v, 64n), 64n), v, e1) : {Nat.is_lt(_, 128n) == True{} : Bool}; hlt))
    case False{} elt:
      nat.ge.not_lt(v, 64n, elt)

def mod64_step.lt(+v: Nat, hlt: {Nat.is_lt(v, 128n) == True{} : Bool}) ->
  {Nat.is_lt(WmI.Int.mod_width.step(64n, v), 64n) == True{} : Bool}:
  mod64_step.lt.go(Nat.is_ge(v, 64n), v, {==}, hlt)

def mod_width64.lt(m: Nat, w: Word(m)) -> {Nat.is_lt(WmI.Int.mod_width.go(64n, m, w), 64n) == True{} : Bool}:
  match m w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      mod64_step.lt(Nat.double(WmI.Int.mod_width.go(64n, p, t)),
        K.p2.fst({Nat.is_lt(Nat.double(WmI.Int.mod_width.go(64n, p, t)), 128n) == True{} : Bool},
                 {Nat.is_lt(1n+Nat.double(WmI.Int.mod_width.go(64n, p, t)), 128n) == True{} : Bool},
                 nat.lt.double(WmI.Int.mod_width.go(64n, p, t), 64n, mod_width64.lt(p, t))))
    case 1n++p WCon{True{}, +t}:
      mod64_step.lt(1n+Nat.double(WmI.Int.mod_width.go(64n, p, t)),
        K.p2.snd({Nat.is_lt(Nat.double(WmI.Int.mod_width.go(64n, p, t)), 128n) == True{} : Bool},
                 {Nat.is_lt(1n+Nat.double(WmI.Int.mod_width.go(64n, p, t)), 128n) == True{} : Bool},
                 nat.lt.double(WmI.Int.mod_width.go(64n, p, t), 64n, mod_width64.lt(p, t))))

def mod64_step.bit(b: Bool, x: Nat) -> Nat:
  match b:
    case False{}: WmI.Int.mod_width.step(64n, Nat.double(x))
    case True{}: WmI.Int.mod_width.step(64n, 1n+Nat.double(x))

def mod64_6.go(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, v: Nat) -> Nat:
  mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, mod64_step.bit(b3, mod64_step.bit(b4, mod64_step.bit(b5, v))))))

def mod64_step.cat(b: Bool, x5: Bool, +lo5: Word(5n)) ->
  {mod64_step.bit(b, Word.to_nat(6n, W.cat(5n, 1n, lo5, WCon{x5, WNil{}}))) ==
   Word.to_nat(6n, WCon{b, lo5}) : Nat}:
  match b x5:
    case False{} False{}:
      +v = Word.to_nat(5n, lo5)
      +h = K.p2.fst({Nat.is_lt(Nat.double(v), 64n) == True{} : Bool}, {Nat.is_lt(1n+Nat.double(v), 64n) == True{} : Bool},
             nat.lt.double(v, 32n, word.to_nat.lt_pow2(5n, lo5)))
      %Equal.sym(Nat, Word.to_nat(6n, W.cat(5n, 1n, lo5, WCon{False{}, WNil{}})), v, to_nat.cat_bit(5n, lo5, False{})) :
        {WmI.Int.mod_width.step(64n, Nat.double(_)) == Nat.double(v) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.double(v), 64n), False{}, nat.lt.not_ge(Nat.double(v), 64n, h)) :
        {Bool.pick(Nat, _, Nat.sub(Nat.double(v), 64n), Nat.double(v)) == Nat.double(v) : Nat}
      {==}
    case True{} False{}:
      +v = Word.to_nat(5n, lo5)
      +h = K.p2.snd({Nat.is_lt(Nat.double(v), 64n) == True{} : Bool}, {Nat.is_lt(1n+Nat.double(v), 64n) == True{} : Bool},
             nat.lt.double(v, 32n, word.to_nat.lt_pow2(5n, lo5)))
      %Equal.sym(Nat, Word.to_nat(6n, W.cat(5n, 1n, lo5, WCon{False{}, WNil{}})), v, to_nat.cat_bit(5n, lo5, False{})) :
        {WmI.Int.mod_width.step(64n, 1n+Nat.double(_)) == 1n+Nat.double(v) : Nat}
      %Equal.sym(Bool, Nat.is_ge(1n+Nat.double(v), 64n), False{}, nat.lt.not_ge(1n+Nat.double(v), 64n, h)) :
        {Bool.pick(Nat, _, Nat.sub(1n+Nat.double(v), 64n), 1n+Nat.double(v)) == 1n+Nat.double(v) : Nat}
      {==}
    case False{} True{}:
      +v = Word.to_nat(5n, lo5)
      %Equal.sym(Nat, Word.to_nat(6n, W.cat(5n, 1n, lo5, WCon{True{}, WNil{}})), Nat.add(v, 32n), to_nat.cat_bit(5n, lo5, True{})) :
        {WmI.Int.mod_width.step(64n, Nat.double(_)) == Nat.double(v) : Nat}
      %Equal.sym(Nat, Nat.double(Nat.add(v, 32n)), Nat.add(Nat.double(v), 64n), nat.double.dist(v, 32n)) :
        {WmI.Int.mod_width.step(64n, _) == Nat.double(v) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.add(Nat.double(v), 64n), 64n), True{}, nat.ge.add_r(Nat.double(v), 64n)) :
        {Bool.pick(Nat, _, Nat.sub(Nat.add(Nat.double(v), 64n), 64n), Nat.add(Nat.double(v), 64n)) == Nat.double(v) : Nat}
      nat.sub.add_r(Nat.double(v), 64n)
    case True{} True{}:
      +v = Word.to_nat(5n, lo5)
      %Equal.sym(Nat, Word.to_nat(6n, W.cat(5n, 1n, lo5, WCon{True{}, WNil{}})), Nat.add(v, 32n), to_nat.cat_bit(5n, lo5, True{})) :
        {WmI.Int.mod_width.step(64n, 1n+Nat.double(_)) == 1n+Nat.double(v) : Nat}
      %Equal.sym(Nat, Nat.double(Nat.add(v, 32n)), Nat.add(Nat.double(v), 64n), nat.double.dist(v, 32n)) :
        {WmI.Int.mod_width.step(64n, 1n+_) == 1n+Nat.double(v) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.add(1n+Nat.double(v), 64n), 64n), True{}, nat.ge.add_r(1n+Nat.double(v), 64n)) :
        {Bool.pick(Nat, _, Nat.sub(Nat.add(1n+Nat.double(v), 64n), 64n), Nat.add(1n+Nat.double(v), 64n)) == 1n+Nat.double(v) : Nat}
      nat.sub.add_r(1n+Nat.double(v), 64n)

def mod64_step.bit_eq(+b: Bool, x: Word(6n)) ->
  {mod64_step.bit(b, Word.to_nat(6n, x)) == Word.to_nat(6n, Word.shl.put(6n, b, x)) : Nat}:
  match x:
    case WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WNil{}}}}}}}:
      mod64_step.cat(b, x5, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WNil{}}}}}})

def shl_put6(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, x: Word(6n)) ->
  {Word.shl.put(6n, b0, Word.shl.put(6n, b1, Word.shl.put(6n, b2, Word.shl.put(6n, b3, Word.shl.put(6n, b4, Word.shl.put(6n, b5, x)))))) ==
   WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}} : Word(6n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}: {==}

def mod64_6.of_word(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +x: Word(6n)) ->
  {mod64_6.go(b0, b1, b2, b3, b4, b5, Word.to_nat(6n, x)) ==
   Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}:
  +x5 = Word.shl.put(6n, b5, x)
  +x4 = Word.shl.put(6n, b4, x5)
  +x3 = Word.shl.put(6n, b3, x4)
  +x2 = Word.shl.put(6n, b2, x3)
  +x1 = Word.shl.put(6n, b1, x2)
  +x0 = Word.shl.put(6n, b0, x1)
  %Equal.sym(Nat, mod64_step.bit(b5, Word.to_nat(6n, x)), Word.to_nat(6n, x5), mod64_step.bit_eq(b5, x)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, mod64_step.bit(b3, mod64_step.bit(b4, _))))) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  %Equal.sym(Nat, mod64_step.bit(b4, Word.to_nat(6n, x5)), Word.to_nat(6n, x4), mod64_step.bit_eq(b4, x5)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, mod64_step.bit(b3, _)))) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  %Equal.sym(Nat, mod64_step.bit(b3, Word.to_nat(6n, x4)), Word.to_nat(6n, x3), mod64_step.bit_eq(b3, x4)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, _))) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  %Equal.sym(Nat, mod64_step.bit(b2, Word.to_nat(6n, x3)), Word.to_nat(6n, x2), mod64_step.bit_eq(b2, x3)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, _)) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  %Equal.sym(Nat, mod64_step.bit(b1, Word.to_nat(6n, x2)), Word.to_nat(6n, x1), mod64_step.bit_eq(b1, x2)) :
    {mod64_step.bit(b0, _) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  %Equal.sym(Nat, mod64_step.bit(b0, Word.to_nat(6n, x1)), Word.to_nat(6n, x0), mod64_step.bit_eq(b0, x1)) :
    {_ == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat}
  Equal.cong(Word(6n), Nat, w => Word.to_nat(6n, w), x0, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}, shl_put6(b0, b1, b2, b3, b4, b5, x))

def fits6.of_lt(+v: Nat, h: {Nat.is_lt(v, 64n) == True{} : Bool}) -> {N.fits(6n, v) == True{} : Bool}:
  N.fits.le(6n, v, 63n, K.lt.le(v, 64n, h), {==})

def mod_width64.step_bit(+p: Nat, b: Bool, +t: Word(p)) ->
  {WmI.Int.mod_width.go(64n, 1n+p, WCon{b, t}) == mod64_step.bit(b, WmI.Int.mod_width.go(64n, p, t)) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def mod_width64.unroll6(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +t: Word(58n)) ->
  {WmI.Int.mod_width(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}) ==
   mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}:
  +t5: Word(59n) = WCon{b5, t}
  +t4: Word(60n) = WCon{b4, t5}
  +t3: Word(61n) = WCon{b3, t4}
  +t2: Word(62n) = WCon{b2, t3}
  +t1: Word(63n) = WCon{b1, t2}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 64n, WCon{b0, t1}), mod64_step.bit(b0, WmI.Int.mod_width.go(64n, 63n, t1)), mod_width64.step_bit(63n, b0, t1)) :
    {_ == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 63n, WCon{b1, t2}), mod64_step.bit(b1, WmI.Int.mod_width.go(64n, 62n, t2)), mod_width64.step_bit(62n, b1, t2)) :
    {mod64_step.bit(b0, _) == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 62n, WCon{b2, t3}), mod64_step.bit(b2, WmI.Int.mod_width.go(64n, 61n, t3)), mod_width64.step_bit(61n, b2, t3)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, _)) == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 61n, WCon{b3, t4}), mod64_step.bit(b3, WmI.Int.mod_width.go(64n, 60n, t4)), mod_width64.step_bit(60n, b3, t4)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, _))) == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 60n, WCon{b4, t5}), mod64_step.bit(b4, WmI.Int.mod_width.go(64n, 59n, t5)), mod_width64.step_bit(59n, b4, t5)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, mod64_step.bit(b3, _)))) == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  %Equal.sym(Nat, WmI.Int.mod_width.go(64n, 59n, WCon{b5, t}), mod64_step.bit(b5, WmI.Int.mod_width.go(64n, 58n, t)), mod_width64.step_bit(58n, b5, t)) :
    {mod64_step.bit(b0, mod64_step.bit(b1, mod64_step.bit(b2, mod64_step.bit(b3, mod64_step.bit(b4, _))))) == mod64_6.go(b0, b1, b2, b3, b4, b5, WmI.Int.mod_width.go(64n, 58n, t)) : Nat}
  {==}

def mod_width.w64(wb: Word(64n)) ->
  {Word.to_nat(6n, Sd.Word.low(6n, 58n, wb)) == WmI.Int.mod_width(64n, wb) : Nat}:
  match wb:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +t}}}}}}:
      +v = WmI.Int.mod_width.go(64n, 58n, t)
      +hlt = mod_width64.lt(58n, t)
      +ev: {Word.to_nat(6n, N.from(6n, v)) == v : Nat} = N.fits.eq(6n, v, fits6.of_lt(v, hlt))
      +e1: {Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) == mod64_6.go(b0, b1, b2, b3, b4, b5, v) : Nat} =
        Equal.sym(Nat, mod64_6.go(b0, b1, b2, b3, b4, b5, v), Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}),
          (%ev : {mod64_6.go(b0, b1, b2, b3, b4, b5, _) == Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}) : Nat};
           mod64_6.of_word(b0, b1, b2, b3, b4, b5, N.from(6n, v))))
      Equal.trans(Nat, Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}),
        mod64_6.go(b0, b1, b2, b3, b4, b5, v),
        WmI.Int.mod_width(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}),
        e1, Equal.sym(Nat, WmI.Int.mod_width(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}),
          mod64_6.go(b0, b1, b2, b3, b4, b5, v), mod_width64.unroll6(b0, b1, b2, b3, b4, b5, t)))

def shift64.shl(+wa: Word(64n), +wb: Word(64n)) ->
  {XE.Exec.shift.eval(XS.Width.w64{}, XS.ShiftOp.shl{}, wa, wb) == WmI.Int.shl(64n, wa, wb) : Word(64n)}:
  Equal.cong(Nat, Word(64n), k => Sd.Word.shl_by(64n, k, wa), Word.to_nat(6n, Sd.Word.low(6n, 58n, wb)), WmI.Int.mod_width(64n, wb), mod_width.w64(wb))

def shift64.shr(+wa: Word(64n), +wb: Word(64n)) ->
  {XE.Exec.shift.eval(XS.Width.w64{}, XS.ShiftOp.shr{}, wa, wb) == WmI.Int.shr_u(64n, wa, wb) : Word(64n)}:
  Equal.cong(Nat, Word(64n), k => Sd.Word.shr_by(64n, k, wa), Word.to_nat(6n, Sd.Word.low(6n, 58n, wb)), WmI.Int.mod_width(64n, wb), mod_width.w64(wb))

# Bridge 3: 32-bit shifts — XE.Exec.shift.eval(w32, shl/shr, pad(xa), pad(xb)) == pad(H.bits(U32.shln/shrn))
def shift32.shl(+xa: Word(32n), +xb: Word(32n)) ->
  {XE.Exec.shift.eval(XS.Width.w32{}, XS.ShiftOp.shl{}, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xb)) ==
   Sd.Word.pad(32n, 32n, H.bits(U32.shln(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31))))) : Word(64n)}:
  +ecnt = Op.shift32.cnt(xb)
  +elo = Op.lo32.pad32(xa)
  %Equal.sym(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, xa)), xa, elo) :
    {Sd.Word.pad(32n, 32n, Sd.Word.shl_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), _)) ==
     Sd.Word.pad(32n, 32n, H.bits(U32.shln(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31))))) : Word(64n)}
  Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z),
    Sd.Word.shl_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), xa),
    H.bits(U32.shln(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
    Equal.trans(Word(32n),
      Sd.Word.shl_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), xa),
      Sd.Word.shl_by(32n, U32.to_nat(U32.and(U32{xb}, 31)), xa),
      H.bits(U32.shln(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
      Equal.cong(Nat, Word(32n), k => Sd.Word.shl_by(32n, k, xa),
        Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), U32.to_nat(U32.and(U32{xb}, 31)), ecnt),
      Equal.sym(Word(32n), H.bits(U32.shln(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
        Sd.Word.shl_by(32n, U32.to_nat(U32.and(U32{xb}, 31)), xa),
        Op.u32.shln.eq(U32.to_nat(U32.and(U32{xb}, 31)), xa))))

def shift32.shr(+xa: Word(32n), +xb: Word(32n)) ->
  {XE.Exec.shift.eval(XS.Width.w32{}, XS.ShiftOp.shr{}, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xb)) ==
   Sd.Word.pad(32n, 32n, H.bits(U32.shrn(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31))))) : Word(64n)}:
  +ecnt = Op.shift32.cnt(xb)
  +elo = Op.lo32.pad32(xa)
  %Equal.sym(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, xa)), xa, elo) :
    {Sd.Word.pad(32n, 32n, Sd.Word.shr_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), _)) ==
     Sd.Word.pad(32n, 32n, H.bits(U32.shrn(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31))))) : Word(64n)}
  Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z),
    Sd.Word.shr_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), xa),
    H.bits(U32.shrn(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
    Equal.trans(Word(32n),
      Sd.Word.shr_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), xa),
      Sd.Word.shr_by(32n, U32.to_nat(U32.and(U32{xb}, 31)), xa),
      H.bits(U32.shrn(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
      Equal.cong(Nat, Word(32n), k => Sd.Word.shr_by(32n, k, xa),
        Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, xb))), U32.to_nat(U32.and(U32{xb}, 31)), ecnt),
      Equal.sym(Word(32n), H.bits(U32.shrn(U32{xa}, U32.to_nat(U32.and(U32{xb}, 31)))),
        Sd.Word.shr_by(32n, U32.to_nat(U32.and(U32{xb}, 31)), xa),
        Op.u32.shrn.eq(U32.to_nat(U32.and(U32{xb}, 31)), xa))))

# Bridge 4: Decode witnesses for ALU ops (1, 41, 33, 9, 49) and setcc (148, 146, 147, 157)
def dec.alu.add(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(1)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.add{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.alu.sub(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(41)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.sub{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.alu.and(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(33)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.and{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.alu.or(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(9)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.or{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.alu.xor(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(49)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.xor{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.setcc.e(+tail: Bs()) ->
  {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(148), Con{Sd.Byte.from_u32(195), tail}}}}) ==
   Some{XD.Decoded{4n, XS.Instr.setcc{XW.Cond.e{}, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  {==}

def dec.setcc.b(+tail: Bs()) ->
  {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(146), Con{Sd.Byte.from_u32(195), tail}}}}) ==
   Some{XD.Decoded{4n, XS.Instr.setcc{XW.Cond.b{}, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  {==}

def dec.setcc.ae(+tail: Bs()) ->
  {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(147), Con{Sd.Byte.from_u32(195), tail}}}}) ==
   Some{XD.Decoded{4n, XS.Instr.setcc{XW.Cond.ae{}, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  {==}

def dec.setcc.ge(+tail: Bs()) ->
  {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(157), Con{Sd.Byte.from_u32(195), tail}}}}) ==
   Some{XD.Decoded{4n, XS.Instr.setcc{XW.Cond.ge{}, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  {==}

# Bridge 5: Wasm.exec helpers for div/rem, extend_u
def extend_u.eq(xa: Word(32n)) -> {Sd.Word.pad(32n, 32n, xa) == Sd.Word.extend(32n, 32n, False{}, xa) : Word(64n)}:
  {==}

def wasm_div_u.zero(+wa: Word(64n), +wb: Word(64n), hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool}) ->
  {WmI.Int.div_u(64n, wa, wb) == None{} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), True{}, hz) : {WmI.Int.div_u.if(64n, _, wa, wb) == None{} : Maybe<&2, Word(64n)>}
  {==}

def wasm_div_u.nz(+wa: Word(64n), +wb: Word(64n), hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool}) ->
  {WmI.Int.div_u(64n, wa, wb) == Some{Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), False{}, hnz) : {WmI.Int.div_u.if(64n, _, wa, wb) == Some{Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))} : Maybe<&2, Word(64n)>}
  {==}

def wasm_rem_u.zero(+wa: Word(64n), +wb: Word(64n), hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool}) ->
  {WmI.Int.rem_u(64n, wa, wb) == None{} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), True{}, hz) : {WmI.Int.rem_u.if(64n, _, wa, wb) == None{} : Maybe<&2, Word(64n)>}
  {==}

def wasm_rem_u.nz(+wa: Word(64n), +wb: Word(64n), hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool}) ->
  {WmI.Int.rem_u(64n, wa, wb) == Some{Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), False{}, hnz) : {WmI.Int.rem_u.if(64n, _, wa, wb) == Some{Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))} : Maybe<&2, Word(64n)>}
  {==}

def wasm_binop.i64_of(+op: Sx.Wasm.Binop, +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>, +ws: Ex.Wasm.Store,
  +r: Maybe<&2, Word(64n)>, e: {Ex.Wasm.ibinop(64n, op, wa, wb) == r : Maybe<&2, Word(64n)>}) ->
  {Ex.Wasm.exec.binop(op, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}, ws) ==
   Ex.Wasm.pushed(Ex.Wasm.got.i64(r, Ex.Wasm.Store.bits(ws)), rest, ws) : Ex.Wasm.Plain}:
  %Equal.sym(Maybe<&2, Word(64n)>, Ex.Wasm.ibinop(64n, op, wa, wb), r, e) :
    {Ex.Wasm.pushed(Ex.Wasm.got.i64(_, Ex.Wasm.Store.bits(ws)), rest, ws) == Ex.Wasm.pushed(Ex.Wasm.got.i64(r, Ex.Wasm.Store.bits(ws)), rest, ws) : Ex.Wasm.Plain}
  {==}

def wasm_binop.i32_of(+op: Sx.Wasm.Binop, +ua: U32, +ub: U32, +rest: List<&2, Sx.Wasm.Value>, +ws: Ex.Wasm.Store,
  +r: Maybe<&2, U32>, e: {Ex.Wasm.op(op, ua, ub) == r : Maybe<&2, U32>}) ->
  {Ex.Wasm.exec.binop(op, Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, rest}}, ws) ==
   Ex.Wasm.pushed(Ex.Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, r), Ex.Wasm.Store.bits(ws)}, rest, ws) : Ex.Wasm.Plain}:
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.op(op, ua, ub), r, e) :
    {Ex.Wasm.pushed(Ex.Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, _), Ex.Wasm.Store.bits(ws)}, rest, ws) ==
     Ex.Wasm.pushed(Ex.Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, r), Ex.Wasm.Store.bits(ws)}, rest, ws) : Ex.Wasm.Plain}
  {==}

def store_with_bits.self(ws: Ex.Wasm.Store) -> {Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)) == ws : Ex.Wasm.Store}:
  match ws:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def u32.eta(x: U32) -> {U32{H.bits(x)} == x : U32}:
  match x:
    case U32{_}: {==}

# Bridge 6: Unified result types for step.one_op and step.one_plain
def EnvSame(+e1: Mc.Env, +e2: Mc.Env) -> Data:
  K.P2({Mc.Env.bss(e2) == Mc.Env.bss(e1) : U32},
  K.P2({Mc.Env.lo(e2) == Mc.Env.lo(e1) : U32},
  K.P2({Mc.Env.hi(e2) == Mc.Env.hi(e1) : U32},
  K.P2({Mc.Env.m0(e2) == Mc.Env.m0(e1) : XM.Bytes},
  K.P2({Mc.Env.depth(e2) == Mc.Env.depth(e1) : Nat},
  K.P2({env.calls(e2) == env.calls(e1) : List<&2, Nat>},
  K.P2({Ct.Env.pages(e2) == Ct.Env.pages(e1) : Word(64n)},
  K.P2({env.batch(e2) == env.batch(e1) : Maybe<&2, Word(64n)>},
  K.P2({env.nxt(e2) == env.nxt(e1) : Word(64n)},
  K.P2({env.stdin(e2) == env.stdin(e1) : Bs()},
  K.P2({env.stdout(e2) == env.stdout(e1) : Bs()},
       {env.mode(e2) == env.mode(e1) : XE.Mode})))))))))))

def env_same.refl(+e: Mc.Env) -> EnvSame(e, e):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))

def PlainNext(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out) -> Data:
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
  Sigma<&2, &2, List<&2, Sx.Wasm.Value>, stk2 =>
  Sigma<&2, &2, U32, d2 =>
  Sigma<&2, &2, U32, p2 =>
  Sigma<&2, &2, U32, ps2 =>
  Sigma<&2, &2, List<&2, Bool>, vs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 46n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits2)),
    K.P2({Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step},
    K.P2(Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)),
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp, 1)),
    K.P2(Wd.StoreRel(e, xb2, ws, nf, argc, tab),
    K.P2(Wd.LocalsMatch(xb2, rbp, locs, mask, 0),
    K.P2(Iv.StackRel(rs2, xb2, rbp, ctx, stk2),
    K.P2(Wd.StackTyped(stk2, vs2),
    K.P2({U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
    K.P2({U32.is_le(d2, p2) == True{} : Bool},
    K.P2({U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
    K.P2({T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
    K.P2({T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
    K.P2({Wd.DefInit(rest, mask) == True{} : Bool},
         {Wd.CallArityOk(rest, n, cn) == True{} : Bool})))))))))))))))))>>>>>>>>>

def PlainTrap(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>) -> Data:
  K.P2(Op.OpTrap(e, rs, xb, bits),
       Sigma<&2, &2, Ex.Wasm.Store, ws2 =>
         {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.trap{ws2} : Ex.Wasm.Step}>)

def PlainRet(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rbp: Word(64n),
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +tw: Bool) -> Data:
  Sigma<&2, &2, Sx.Wasm.Value, v =>
    K.P2(Wd.ValTyped(v, tw),
    K.P2(Op.OpRet(e, rs, xb, bits, rbp, v),
         {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.done{[v], ws} : Ex.Wasm.Step}))>

def PlainRes(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out) -> Data:
  Either<&2, &2,
    PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout),
    Either<&2, &2,
      PlainTrap(e, rs, xb, bits, fx, ws, wx, w_rest, labels, results, stk, locs),
      PlainRet(e, rs, xb, bits, rbp, fx, ws, wx, w_rest, labels, results, stk, locs, tw)>>

# Combinator: lift Op.OpOk into PlainNext (reused by all 27 ops)
def lift.op_ok(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +bs_x: Bs(), +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +stk2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +d2: U32, +p2: U32, +ps2: U32, +vs2: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x)))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step},
  +hst2: Wd.StackTyped(stk2, vs2),
  +hd2_len: {U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
  +hd2_le: {U32.is_le(d2, p2) == True{} : Bool},
  +hp2_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  q: Op.OpOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, bs_x, stk2)) ->
  PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  (+hal, (+hhi, _)) = hfs
  (+k, (+rs2, (+xb2, (+bits2, (hge, (hle24, (hsteps, (+erip, (hp2, (+hb, hstk2)))))))))) = q
  +hcm = call_mem.of_below_m1(xb, xb2, rbp, m, hhi, hm, hb)
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_rest)
  (k, (rs2, (xb2, (bits2, (stk2, (d2, (p2, (ps2, (vs2,
    (hge, (K.le.trans(k, 24n, 46n, hle24, {==}), (hsteps, (hw, (hc_r2, (hp2, (hcm,
      (Wd.store_rel.below(e, xb, xb2, Iv.SlotAddr(rbp, U32.inc(m)), ws, nf, argc, tab, hsr, hb),
      (Wd.locals_match.below(xb, xb2, rbp, m, locs, mask, 0, hal, hhi, Q.lt.trans(m, 4294967294, 4294967295, hm, {==}), hfl, hlm, hb),
      (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, hca2))))))))))))))))))))))))))

# StackTyped CPS unpacking helpers (eliminating impossible cases without computed destructuring)
def pop1_any(-R: Type, stk: List<&2, Sx.Wasm.Value>, +w0: Bool, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{w0, us}),
  k: @+v: Sx.Wasm.Value -> @+r: List<&2, Sx.Wasm.Value> ->
     {stk == Con{v, r} : List<&2, Sx.Wasm.Value>} -> Wd.ValTyped(v, w0) -> Wd.StackTyped(r, us) -> R) -> R:
  match stk hst:
    case Nil{} e: Empty.absurd(R, e)
    case Con{v, r} p:
      (hv, hr) = p
      k(v, r, {==}, hv, hr)

def on_i64(-R: Type, v: Sx.Wasm.Value, h: Wd.ValTyped(v, True{}),
  k: @+w: Word(64n) -> {v == Sx.Wasm.Value.i64{w} : Sx.Wasm.Value} -> R) -> R:
  match v h:
    case Sx.Wasm.Value.i64{w} _: k(w, {==})
    case Sx.Wasm.Value.i32{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.f32{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.f64{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.v128{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.null{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.func{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.extern{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.exn{_} e: Empty.absurd(R, e)

def on_i32(-R: Type, v: Sx.Wasm.Value, h: Wd.ValTyped(v, False{}),
  k: @+x: Word(32n) -> {v == Sx.Wasm.Value.i32{U32{x}} : Sx.Wasm.Value} -> R) -> R:
  match v h:
    case Sx.Wasm.Value.i32{U32{x}} _: k(x, {==})
    case Sx.Wasm.Value.i64{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.f32{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.f64{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.v128{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.null{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.func{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.extern{_} e: Empty.absurd(R, e)
    case Sx.Wasm.Value.exn{_} e: Empty.absurd(R, e)

def pop1_i64(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{True{}, us}),
  k: @+wa: Word(64n) -> @+r1: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i64{wa}, r1} : List<&2, Sx.Wasm.Value>} -> Wd.StackTyped(r1, us) -> R) -> R:
  pop1_any(R, stk, True{}, us, hst,
    va => r1 => es1 => hva => hst_r =>
      on_i64(R, va, hva, wa => eva =>
        k(wa, r1, Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{va, r1}, Con{Sx.Wasm.Value.i64{wa}, r1}, es1,
          Equal.cong(Sx.Wasm.Value, List<&2, Sx.Wasm.Value>, z => Con{z, r1}, va, Sx.Wasm.Value.i64{wa}, eva)), hst_r)))

def pop1_i32(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{False{}, us}),
  k: @+xa: Word(32n) -> @+r1: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i32{U32{xa}}, r1} : List<&2, Sx.Wasm.Value>} -> Wd.StackTyped(r1, us) -> R) -> R:
  pop1_any(R, stk, False{}, us, hst,
    va => r1 => es1 => hva => hst_r =>
      on_i32(R, va, hva, xa => eva =>
        k(xa, r1, Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{va, r1}, Con{Sx.Wasm.Value.i32{U32{xa}}, r1}, es1,
          Equal.cong(Sx.Wasm.Value, List<&2, Sx.Wasm.Value>, z => Con{z, r1}, va, Sx.Wasm.Value.i32{U32{xa}}, eva)), hst_r)))

def pop2_i64(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{True{}, Con{True{}, us}}),
  k: @+wa: Word(64n) -> @+wb: Word(64n) -> @+r2: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>} -> Wd.StackTyped(r2, us) -> R) -> R:
  pop1_i64(R, stk, Con{True{}, us}, hst,
    wb => r1 => es1 => hs1 =>
      pop1_i64(R, r1, us, hs1,
        wa => r2 => es2 => hst_r =>
          k(wa, wb, r2, Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, r1},
            Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, es1,
            Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, z => Con{Sx.Wasm.Value.i64{wb}, z}, r1, Con{Sx.Wasm.Value.i64{wa}, r2}, es2)), hst_r)))

def pop2_i32(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{False{}, Con{False{}, us}}),
  k: @+xa: Word(32n) -> @+xb: Word(32n) -> @+r2: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i32{U32{xb}}, Con{Sx.Wasm.Value.i32{U32{xa}}, r2}} : List<&2, Sx.Wasm.Value>} -> Wd.StackTyped(r2, us) -> R) -> R:
  pop1_i32(R, stk, Con{False{}, us}, hst,
    xb => r1 => es1 => hs1 =>
      pop1_i32(R, r1, us, hs1,
        xa => r2 => es2 => hst_r =>
          k(xa, xb, r2, Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xb}}, r1},
            Con{Sx.Wasm.Value.i32{U32{xb}}, Con{Sx.Wasm.Value.i32{U32{xa}}, r2}}, es1,
            Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, z => Con{Sx.Wasm.Value.i32{U32{xb}}, z}, r1, Con{Sx.Wasm.Value.i32{U32{xa}}, r2}, es2)), hst_r)))

def pop3_sel(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{False{}, Con{True{}, Con{True{}, us}}}),
  k: @+vx: Sx.Wasm.Value -> @+vy: Sx.Wasm.Value -> @+wc: Word(32n) -> @+r3: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}} : List<&2, Sx.Wasm.Value>} ->
     Wd.ValTyped(vx, True{}) -> Wd.ValTyped(vy, True{}) -> Wd.StackTyped(r3, us) -> R) -> R:
  pop1_i32(R, stk, Con{True{}, Con{True{}, us}}, hst,
    wc => r1 => es1 => hs1 =>
      pop1_any(R, r1, True{}, Con{True{}, us}, hs1,
        vy => r2 => es2 => hvy => hs2 =>
          pop1_any(R, r2, True{}, us, hs2,
            vx => r3 => es3 => hvx => hst_r =>
              k(vx, vy, wc, r3,
                Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{wc}}, r1},
                  Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}}, es1,
                  (%Equal.sym(List<&2, Sx.Wasm.Value>, r1, Con{vy, r2}, es2) : {Con{Sx.Wasm.Value.i32{U32{wc}}, _} == Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}} : List<&2, Sx.Wasm.Value>};
                   %Equal.sym(List<&2, Sx.Wasm.Value>, r2, Con{vx, r3}, es3) : {Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, _}} == Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}} : List<&2, Sx.Wasm.Value>}; {==})),
                hvx, hvy, hst_r))))

# ---------------------------------------------------------------------------
# 2. step.one_op: All 29 Em.Opcode cases
# ---------------------------------------------------------------------------

def step.one_op.div_rem(z: Bool, is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d: U32, +p: U32, +ps: U32, +wa: Word(64n), +wb: Word(64n), +r_stk: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ez: {Sd.Word.is_zero(64n, wb) == z : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}),
  +hst_r: Wd.StackTyped(r_stk, us),
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r_stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc_op: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div(is_rem, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.div(is_rem, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div(is_rem, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.div(is_rem, Ob.Ctx{m, Ob.Spills.of(peak0)}, d))))))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Bool.pick(Sx.Wasm.Binop, is_rem, Sx.Wasm.Binop.rem{False{}}, Sx.Wasm.Binop.div{False{}})},
    rest, tail_bs, w_rest, labels, results, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}, locs, mask, tw, tout):
  match z is_rem:
    case True{} False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
      +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
      +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
      +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
      +htrap = Op.step.emit.div.zero(False{}, e, rs, xb, bits, ctx, d, rsp, rbp, wa, wb, r_stk, ez, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
      +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws) == Ex.Wasm.Plain.trap{ws} : Ex.Wasm.Plain} =
        Equal.trans(Ex.Wasm.Plain,
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws),
          Ex.Wasm.Plain.trap{Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
          Ex.Wasm.Plain.trap{ws},
          wasm_binop.i64_of(Sx.Wasm.Binop.div{False{}}, wa, wb, r_stk, ws, None{}, wasm_div_u.zero(wa, wb, ez)),
          Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.trap{z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws), Ex.Wasm.Plain.trap{ws}, hw_p)
      Inr{Inl{(htrap, (ws, hw))}}
    case True{} True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
      +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
      +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
      +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
      +htrap = Op.step.emit.div.zero(True{}, e, rs, xb, bits, ctx, d, rsp, rbp, wa, wb, r_stk, ez, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
      +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws) == Ex.Wasm.Plain.trap{ws} : Ex.Wasm.Plain} =
        Equal.trans(Ex.Wasm.Plain,
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws),
          Ex.Wasm.Plain.trap{Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
          Ex.Wasm.Plain.trap{ws},
          wasm_binop.i64_of(Sx.Wasm.Binop.rem{False{}}, wa, wb, r_stk, ws, None{}, wasm_rem_u.zero(wa, wb, ez)),
          Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.trap{z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws), Ex.Wasm.Plain.trap{ws}, hw_p)
      Inr{Inl{(htrap, (ws, hw))}}
    case False{} False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
      +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
      +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
      +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
      +wx: Sx.Wasm.Instr = Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}
      +q = Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))
      +r = Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))
      +hop = Op.step.emit.div.nz(False{}, e, rs, xb, bits, ctx, d, rsp, rbp, wa, wb, q, r, r_stk, ez, {==}, {==}, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
      +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{q}, r_stk}
      +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
        Equal.trans(Ex.Wasm.Plain,
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws),
          Ex.Wasm.Plain.ok{stk2, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
          Ex.Wasm.Plain.ok{stk2, ws},
          wasm_binop.i64_of(Sx.Wasm.Binop.div{False{}}, wa, wb, r_stk, ws, Some{q}, wasm_div_u.nz(wa, wb, ez)),
          Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step} =
        Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.div{False{}}, stk, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p)
      +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)
      +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)), hd_le)
      Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx,
        Xe.pure.bs(o => Ob.Emit.div(False{}, ctx, d, o), Xe.pure.div(False{}, ctx, d)), rest, tail_bs, w_rest, labels, results,
        stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{True{}, us}, tw, tout,
        hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, htyp2, hseen2, hdef2, hca2, hop)}
    case False{} True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
      +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
      +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
      +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
      +wx: Sx.Wasm.Instr = Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}
      +q = Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))
      +r = Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb))
      +hop = Op.step.emit.div.nz(True{}, e, rs, xb, bits, ctx, d, rsp, rbp, wa, wb, q, r, r_stk, ez, {==}, {==}, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
      +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{r}, r_stk}
      +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
        Equal.trans(Ex.Wasm.Plain,
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws),
          Ex.Wasm.Plain.ok{stk2, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
          Ex.Wasm.Plain.ok{stk2, ws},
          wasm_binop.i64_of(Sx.Wasm.Binop.rem{False{}}, wa, wb, r_stk, ws, Some{r}, wasm_rem_u.nz(wa, wb, ez)),
          Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step} =
        Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
          Ex.Wasm.exec.binop(Sx.Wasm.Binop.rem{False{}}, stk, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p)
      +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)
      +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)), hd_le)
      Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx,
        Xe.pure.bs(o => Ob.Emit.div(True{}, ctx, d, o), Xe.pure.div(True{}, ctx, d)), rest, tail_bs, w_rest, labels, results,
        stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{True{}, us}, tw, tout,
        hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, htyp2, hseen2, hdef2, hca2, hop)}

# Helper for binary i64/i32 ops: extracts common bin64/bin32/cmp/shift64/shift32 boilerplate!
def step.one_op.bin64_alu(+op_b: U32, +aop: XS.AluOp, +wbop: Sx.Wasm.Binop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d: U32, +p: U32, +ps: U32, +wa: Word(64n), +wb: Word(64n), +wres: Word(64n), +fl: XW.Flags,
  +r_stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hev: {XE.Alu.eval64(aop, wa, wb) == XE.AluRes{wres, fl, True{}} : XE.AluRes},
  +he_w: {Ex.Wasm.ibinop(64n, wbop, wa, wb) == Some{wres} : Maybe<&2, Word(64n)>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}),
  +hst_r: Wd.StackTyped(r_stk, us),
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r_stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc_op: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.bin64(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.bin64(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.bin64(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.bin64(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d))))))) ->
  PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, rest, tail_bs, w_rest, labels, results,
    Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +q = Op.step.emit.bin64(e, rs, xb, bits, op_b, aop, ctx, d, rsp, rbp, wa, wb, wres, fl, r_stk, hop, hev, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
  +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wres}, r_stk}
  +hw_p: {Ex.Wasm.exec.binop(wbop, stk, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.trans(Ex.Wasm.Plain,
      Ex.Wasm.exec.binop(wbop, stk, ws),
      Ex.Wasm.Plain.ok{stk2, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
      Ex.Wasm.Plain.ok{stk2, ws},
      wasm_binop.i64_of(wbop, wa, wb, r_stk, ws, Some{wres}, he_w),
      Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step} =
    Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
      Ex.Wasm.exec.binop(wbop, stk, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p)
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)), hd_le)
  lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop},
    Xe.pure.bs(o => Ob.Emit.bin64(op_b, ctx, d, o), Xe.pure.bin64(op_b, ctx, d)), rest, tail_bs, w_rest, labels, results,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, htyp2, hseen2, hdef2, hca2, q)

def step.one_op.bin32_alu(+op_b: U32, +aop: XS.AluOp, +wbop: Sx.Wasm.Binop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d: U32, +p: U32, +ps: U32, +ua: U32, +ub: U32, +ures: U32, +fl: XW.Flags,
  +r_stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), 79)) == False{} : Bool},
  +hev: {XE.Alu.eval32.go(aop, H.bits(ua), H.bits(ub)) == XE.AluRes{Sd.Word.pad(32n, 32n, H.bits(ures)), fl, True{}} : XE.AluRes},
  +he_w: {Ex.Wasm.op(wbop, ua, ub) == Some{ures} : Maybe<&2, U32>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, r_stk}}),
  +hst_r: Wd.StackTyped(r_stk, us),
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r_stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc_op: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.bin32(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.bin32(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.bin32(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.bin32(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d))))))) ->
  PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, rest, tail_bs, w_rest, labels, results,
    Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, r_stk}}, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +q = Op.step.emit.bin32(e, rs, xb, bits, op_b, aop, ctx, d, rsp, rbp, ua, ub, ures, fl, r_stk, hop, hnr, hev, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
  +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, r_stk}}
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{ures}, r_stk}
  +hw_p: {Ex.Wasm.exec.binop(wbop, stk, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    (%Equal.sym(Maybe<&2, U32>, Ex.Wasm.op(wbop, ua, ub), Some{ures}, he_w) :
      {Ex.Wasm.pushed(Ex.Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, _), Ex.Wasm.Store.bits(ws)}, r_stk, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain};
     Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step} =
    Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, results, locs),
      Ex.Wasm.exec.binop(wbop, stk, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p)
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)), hd_le)
  lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop},
    Xe.pure.bs(o => Ob.Emit.bin32(op_b, ctx, d, o), Xe.pure.bin32(op_b, ctx, d)), rest, tail_bs, w_rest, labels, results,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, htyp2, hseen2, hdef2, hca2, q)

def step.one_op.cmp64(+cc: U32, +cond: XW.Cond, +rop: Sx.Wasm.Relop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d: U32, +p: U32, +ps: U32, +wa: Word(64n), +wb: Word(64n), +bres: Bool,
  +r_stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  hcc: @+tail: Bs() -> {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(cc), Con{Sd.Byte.from_u32(195), tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.setcc{cond, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
  +hcond: {XW.Cond.holds(cond, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == bres : Bool},
  +herel: {Ex.Wasm.irelop(64n, rop, wa, wb) == bres : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}),
  +hst_r: Wd.StackTyped(r_stk, us),
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r_stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc_op: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.cmp(cc, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.cmp(cc, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.cmp(cc, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.cmp(cc, Ob.Ctx{m, Ob.Spills.of(peak0)}, d))))))) ->
  PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, rop}, rest, tail_bs, w_rest, labels, results,
    Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +q = Op.step.emit.cmp(e, rs, xb, bits, cc, cond, ctx, d, rsp, rbp, wa, wb, bres, r_stk, hcc, hcond, hd_len, hfs, hsf, hp_reg, hstk, cs, hc_op)
  +stk: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r_stk}}
  +stk2: List<&2, Sx.Wasm.Value> = Con{Ex.Wasm.bool(bres), r_stk}
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, rop}, w_rest}, labels, results, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(Bool, Ex.Wasm.irelop(64n, rop, wa, wb), bres, herel) :
      {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, Con{Ex.Wasm.bool(_), r_stk}, locs}, ws} == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step}; {==})
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r_stk), hd_len)), hd_le)
  lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, rop},
    Xe.pure.bs(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d)), rest, tail_bs, w_rest, labels, results,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, htyp2, hseen2, hdef2, hca2, q)

def val_typed.pick(b: Bool, +vy: Sx.Wasm.Value, +vx: Sx.Wasm.Value,
  hvy: Wd.ValTyped(vy, True{}), hvx: Wd.ValTyped(vx, True{})) ->
  Wd.ValTyped(Bool.pick(Sx.Wasm.Value, b, vy, vx), True{}):
  match b:
    case True{}: hvy
    case False{}: hvx

def low_code.return_rest(x: Em.Instr, +xs: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +vs: List<&2, Bool>) ->
  {T.As.typed(Lo.Low.code(Con{Em.Instr.op{Em.Opcode.return{}}, Con{x, xs}}, n), cn, tw, vs) == None{} : Maybe<&2, T.Out>}:
  match x:
    case Em.Instr.op{_}: {==}
    case Em.Instr.i64{_, _}: {==}
    case Em.Instr.mask{_}: {==}
    case Em.Instr.ctor{_, _, _}: {==}
    case Em.Instr.kind{_}: {==}
    case Em.Instr.lab{_}: {==}
    case Em.Instr.ref{_, _, _, _}: {==}
    case Em.Instr.i32{_}: {==}
    case Em.Instr.get{_}: {==}
    case Em.Instr.set{_}: {==}
    case Em.Instr.tee{_}: {==}
    case Em.Instr.reg{_}: {==}
    case Em.Instr.reg_set{_}: {==}
    case Em.Instr.load{_}: {==}
    case Em.Instr.store{_}: {==}
    case Em.Instr.load8{}: {==}
    case Em.Instr.store8{}: {==}
    case Em.Instr.grow{}: {==}
    case Em.Instr.call{_, _}: {==}
    case Em.Instr.jump{_, _}: {==}
    case Em.Instr.goto{_}: {==}
    case Em.Instr.if{_, _}: {==}
    case Em.Instr.when{_}: {==}
    case Em.Instr.flat_grow{}: {==}
    case Em.Instr.flat_store{}: {==}
    case Em.Instr.flat_load{}: {==}

# Main opcode dispatcher: all 29 Em.Opcode constructors
def list.take0(r: List<&2, Sx.Wasm.Value>) -> {List.take(&2, Sx.Wasm.Value, r, 0n) == Nil{} : List<&2, Sx.Wasm.Value>}:
  match r:
    case Nil{}: {==}
    case Con{_, _}: {==}

def step.one_op.ret(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +b: Bool, +tw: Bool, +tout: T.Out,
  +v: Sx.Wasm.Value, +r_stk: List<&2, Sx.Wasm.Value>,
  +estk: {stk == Con{v, r_stk} : List<&2, Sx.Wasm.Value>},
  +hv: Wd.ValTyped(v, b),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +ht: {T.when(V.same(b, tw), Some{T.Out.dead{}}) == Some{tout} : Maybe<&2, T.Out>},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.return{}}, Nil{}}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.return{}, Nil{}, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +esw: {V.same(b, tw) == True{} : Bool} = T.when.ok(V.same(b, tw), Some{T.Out.dead{}}, tout, ht)
  +ebw: {b == tw : Bool} = V.same.eq(b, tw, esw)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r_stk}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r_stk) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hc_op = code_span.pure.fst(o => Ob.Emit.op(Em.Opcode.return{}, ctx, d, o), Xe.pure.op(Em.Opcode.return{}, ctx, d),
    Xe.Code.bytes(Nil{}, ctx, 0, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hret = Op.step.op.return(e, rs, xb, bits, ctx, d, rsp, rbp, v, r_stk, hd_len_c, hfs, hr8, hp_reg, hstk_c, cs, hc_op)
  +hvw: Wd.ValTyped(v, tw) = (%ebw : Wd.ValTyped(v, _); hv)
  +eres: {Ex.Wasm.results(Con{v, r_stk}, 1n) == [v] : List<&2, Sx.Wasm.Value>} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, List.take(&2, Sx.Wasm.Value, r_stk, 0n), Nil{}, list.take0(r_stk)) :
      {List.reverse(&2, Sx.Wasm.Value, Con{v, _}) == [v] : List<&2, Sx.Wasm.Value>}; {==})
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.done{[v], ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{v, r_stk}, estk) : {Ex.Wasm.Step.done{Ex.Wasm.results(_, 1n), ws} == Ex.Wasm.Step.done{[v], ws} : Ex.Wasm.Step};
     Equal.cong(List<&2, Sx.Wasm.Value>, Ex.Wasm.Step, z => Ex.Wasm.Step.done{z, ws}, Ex.Wasm.results(Con{v, r_stk}, 1n), [v], eres))
  Inr{Inr{(v, (hvw, (hret, hw)))}}

def step.one_op.select(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +vx: Sx.Wasm.Value, +vy: Sx.Wasm.Value, +wc: Word(32n), +r3: List<&2, Sx.Wasm.Value>,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}} : List<&2, Sx.Wasm.Value>},
  +hvx: Wd.ValTyped(vx, True{}), +hvy: Wd.ValTyped(vy, True{}), +hst_r: Wd.StackTyped(r3, us),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.select{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 3n+List.length(&2, Sx.Wasm.Value, r3) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 2), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 2), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.select(e, rs, xb, bits, ctx, d, rsp, rbp, vx, vy, wc, r3, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +vres = Bool.pick(Sx.Wasm.Value, U32.is_zero(U32{wc}), vy, vx)
  +stk2: List<&2, Sx.Wasm.Value> = Con{vres, r3}
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.select{None{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, r3}}}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.select(_, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step}; {==})
  +hvres = val_typed.pick(U32.is_zero(U32{wc}), vy, vx, hvy, hvx)
  +hd2_len = u32.sub2.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r3), hd_len_c)
  +hd2_le = Op.u32.le.trans(U32.sub(d, 2), d, p, u32.sub2.le(d, 1n+List.length(&2, Sx.Wasm.Value, r3), hd_len_c), hd_le)
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.select{None{}},
    Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, U32.sub(d, 2), p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (hvres, hst_r), hd2_len, hd2_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.bin64_wrap(+op_b: U32, +aop: XS.AluOp, +wbop: Sx.Wasm.Binop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +wb: Word(64n), +wres: Word(64n), +fl: XW.Flags,
  +r2: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>},
  hdec: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), bs) ==
     XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +heval: {XE.Alu.eval64(aop, wa, wb) == XE.AluRes{wres, fl, True{}} : XE.AluRes},
  +hw_op: {Ex.Wasm.ibinop(64n, wbop, wa, wb) == Some{wres} : Maybe<&2, Word(64n)>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.bin64(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hc_op = code_span.pure.fst(o => Ob.Emit.bin64(op_b, ctx, d, o), Xe.pure.bin64(op_b, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.bin64(op_b, ctx, d, o), Xe.pure.bin64(op_b, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +res = step.one_op.bin64_alu(op_b, aop, wbop, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    rest, tail_bs, w_rest, labels, 1n, d, p, ps, wa, wb, wres, fl,
    r2, locs, mask, us, tw, tout, hdec, heval, hw_op, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk_c, hst_r, hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, hc_op, hc_rest)
  Inl{(%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, estk) :
    PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)}

def step.one_op.mul64(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +wb: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.mul{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.mul64(e, rs, xb, bits, ctx, d, rsp, rbp, wa, wb, r2, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{Word.mul(64n, wa, wb)}, r2}
  +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)), hd_le)
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}},
    Xe.pure.bs(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.div_wrap(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +wb: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.div(is_rem, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Bool.pick(Sx.Wasm.Binop, is_rem, Sx.Wasm.Binop.rem{False{}}, Sx.Wasm.Binop.div{False{}})},
    rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hc_op = code_span.pure.fst(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +res = step.one_op.div_rem(Sd.Word.is_zero(64n, wb), is_rem, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    rest, tail_bs, w_rest, labels, 1n, d, p, ps, wa, wb, r2, locs, mask, us, tw, tout, {==},
    hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk_c, hst_r, hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, hc_op, hc_rest)
  (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, estk) :
    PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Bool.pick(Sx.Wasm.Binop, is_rem, Sx.Wasm.Binop.rem{False{}}, Sx.Wasm.Binop.div{False{}})},
      rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)

def step.one_op.shift64(+ext: U32, +sop: XS.ShiftOp, +wbop: Sx.Wasm.Binop, +b0: Bool, +b1: Bool, +b2: Bool,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +wb: Word(64n), +wres: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>},
  +hext: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +hbits: {ext == Dc.Reg4(b0, b1, b2, False{}) : U32},
  +heval: {XE.Exec.shift.eval(XS.Width.w64{}, sop, wa, wb) == wres : Word(64n)},
  +hw_op: {Ex.Wasm.ibinop(64n, wbop, wa, wb) == Some{wres} : Maybe<&2, Word(64n)>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.shift(True{}, ext, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.shift(True{}, ext, ctx, d, o), Xe.pure.shift(True{}, ext, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.shift(True{}, ext, ctx, d, o), Xe.pure.shift(True{}, ext, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.shift64(e, rs, xb, bits, ext, sop, hext, b0, b1, b2, hbits, ctx, d, rsp, rbp, wa, wb, wres, r2, heval, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{wres}, r2}
  +hw_p: {Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.trans(Ex.Wasm.Plain,
      Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, ws),
      Ex.Wasm.Plain.ok{stk2, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
      Ex.Wasm.Plain.ok{stk2, ws},
      wasm_binop.i64_of(wbop, wa, wb, r2, ws, Some{wres}, hw_op),
      Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.binop(wbop, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)), hd_le)
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, wbop},
    Xe.pure.bs(o => Ob.Emit.shift(True{}, ext, ctx, d, o), Xe.pure.shift(True{}, ext, ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.cmp64_wrap(+cc: U32, +cond: XW.Cond, +rop: Sx.Wasm.Relop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +wb: Word(64n), +bres: Bool, +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}} : List<&2, Sx.Wasm.Value>},
  hdec: @+tail: Bs() ->
    {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(cc), Con{Sd.Byte.from_u32(195), tail}}}}) ==
     Some{XD.Decoded{4n, XS.Instr.setcc{cond, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
  +hcond: {XW.Cond.holds(cond, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == bres : Bool},
  +hrop: {Ex.Wasm.irelop(64n, rop, wa, wb) == bres : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.cmp(cc, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, rop}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hc_op = code_span.pure.fst(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +res = step.one_op.cmp64(cc, cond, rop, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    rest, tail_bs, w_rest, labels, 1n, d, p, ps, wa, wb, bres,
    r2, locs, mask, us, tw, tout, hdec, hcond, hrop, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk_c, hst_r, hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, hc_op, hc_rest)
  Inl{(%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, r2}}, estk) :
    PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, rop}, rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)}

def step.one_op.eqz64(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wa}, r1} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.eqz{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.eqz64(e, rs, xb, bits, ctx, d, rsp, rbp, wa, r1, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, wa)), r1}
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wa}, r1}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.eqz(_, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step}; {==})
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
    Xe.pure.bs(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, d, p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.bin32_wrap(+op_b: U32, +aop: XS.AluOp, +wbop: Sx.Wasm.Binop,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +xb_w: Word(32n), +ures: U32, +fl: XW.Flags,
  +r2: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}} : List<&2, Sx.Wasm.Value>},
  hdec: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), bs) ==
     XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op_b)), 79)) == False{} : Bool},
  +heval: {XE.Alu.eval32.go(aop, xa_w, xb_w) == XE.AluRes{Sd.Word.pad(32n, 32n, H.bits(ures)), fl, True{}} : XE.AluRes},
  +hw_op: {Ex.Wasm.op(wbop, U32{xa_w}, U32{xb_w}) == Some{ures} : Maybe<&2, U32>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.bin32(op_b, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +ua: U32 = U32{xa_w}
  +ub: U32 = U32{xb_w}
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hc_op = code_span.pure.fst(o => Ob.Emit.bin32(op_b, ctx, d, o), Xe.pure.bin32(op_b, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.bin32(op_b, ctx, d, o), Xe.pure.bin32(op_b, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +res = step.one_op.bin32_alu(op_b, aop, wbop, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    rest, tail_bs, w_rest, labels, 1n, d, p, ps, ua, ub, ures, fl,
    r2, locs, mask, us, tw, tout, hdec, hnr, heval, hw_op, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk_c, hst_r, hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, hc_op, hc_rest)
  Inl{(%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, r2}}, estk) :
    PlainNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)}

def step.one_op.mul32(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +xb_w: Word(32n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.mul32{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.mul32(e, rs, xb, bits, ctx, d, rsp, rbp, xa_w, xb_w, r2, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{U32{Word.mul(32n, xa_w, xb_w)}}, r2}
  +hw_p: {Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.binop(Sx.Wasm.Binop.mul{}, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)), hd_le)
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}},
    Xe.pure.bs(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.shift32(+ext: U32, +sop: XS.ShiftOp, +wbop: Sx.Wasm.Binop, +b0: Bool, +b1: Bool, +b2: Bool,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +xb_w: Word(32n), +ures: U32, +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hext: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +hbits: {ext == Dc.Reg4(b0, b1, b2, False{}) : U32},
  +heval: {XE.Exec.shift.eval(XS.Width.w32{}, sop, Sd.Word.pad(32n, 32n, xa_w), Sd.Word.pad(32n, 32n, xb_w)) == Sd.Word.pad(32n, 32n, H.bits(ures)) : Word(64n)},
  +hw_op: {Ex.Wasm.op(wbop, U32{xa_w}, U32{xb_w}) == Some{ures} : Maybe<&2, U32>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r2, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Emit.shift(False{}, ext, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d),
    Xe.Code.bytes(rest, ctx, U32.sub(d, 1), n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q0 = Op.step.emit.shift32(e, rs, xb, bits, ext, sop, hext, b0, b1, b2, hbits, ctx, d, rsp, rbp, xa_w, xb_w, H.bits(ures), r2, heval, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{ures}, r2}
  +q: Op.OpOk(e, rs, xb, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d)), stk2) =
    (%u32.eta(ures) : Op.OpOk(e, rs, xb, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d)), Con{Sx.Wasm.Value.i32{_}, r2}); q0)
  +hw_p: {Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.trans(Ex.Wasm.Plain,
      Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, ws),
      Ex.Wasm.Plain.ok{stk2, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws))},
      Ex.Wasm.Plain.ok{stk2, ws},
      wasm_binop.i32_of(wbop, U32{xa_w}, U32{xb_w}, r2, ws, Some{ures}, hw_op),
      Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws)))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.binop(wbop, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.binop(wbop, Con{Sx.Wasm.Value.i32{U32{xb_w}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r2}}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  +hd1_len = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)
  +hd1_le = Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, u32.sub1.lt(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len_c)), hd_le)
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, wbop},
    Xe.pure.bs(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, U32.sub(d, 1), p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd1_len, hd1_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.eqz32(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.eqz32{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.eqz32(e, rs, xb, bits, ctx, d, rsp, rbp, xa_w, r1, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Ex.Wasm.bool(U32.is_zero(U32{xa_w})), r1}
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.eqz(_, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step}; {==})
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
    Xe.pure.bs(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, d, p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.wrap(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +wa: Word(64n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{wa}, r1} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.wrap{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.wrap(e, rs, xb, bits, ctx, d, rsp, rbp, wa, r1, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, wa)}}, r1}
  +hw_p: {Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Con{Sx.Wasm.Value.i64{wa}, r1}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{wa}, r1}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Con{Sx.Wasm.Value.i64{wa}, r1}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
    Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, d, p, ps, Con{False{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.extend(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.extend{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.extend(e, rs, xb, bits, ctx, d, rsp, rbp, xa_w, r1, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, xa_w)}, r1}
  +hw_p: {Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}},
    Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, d, p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, q)}

def step.one_op.extend_s(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>,
  +xa_w: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1} : List<&2, Sx.Wasm.Value>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +ht: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{Em.Opcode.extend_s{}}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
  +hstk_c: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hd_len_c: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} = (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hd_peak = Op.u32.le.trans(d, p, peak0, hd_le, Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0,
    Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le))
  +hsf = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_peak)
  +hc_op = code_span.pure.fst(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Op.step.emit.extend_s(e, rs, xb, bits, ctx, d, rsp, rbp, xa_w, r1, hd_len_c, hfs, hsf, hp_reg, hstk_c, cs, hc_op)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, True{}, xa_w)}, r1}
  +hw_p: {Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, ws) == Ex.Wasm.Plain.ok{stk2, ws} : Ex.Wasm.Plain} =
    Equal.cong(Ex.Wasm.Store, Ex.Wasm.Plain, z => Ex.Wasm.Plain.ok{stk2, z}, Ex.Wasm.Store.with_bits(ws, Ex.Wasm.Store.bits(ws)), ws, store_with_bits.self(ws))
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, w_rest}, labels, 1n, stk, locs}, ws) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, estk) :
      {Ex.Wasm.step.plain(Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, _, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk2, locs}, ws} : Ex.Wasm.Step};
     Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, z => Ex.Wasm.step.plain(z, w_rest, labels, 1n, locs),
       Ex.Wasm.exec.cvtop(Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Con{Sx.Wasm.Value.i32{U32{xa_w}}, r1}, ws), Ex.Wasm.Plain.ok{stk2, ws}, hw_p))
  Inl{lift.op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}},
    Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)), rest, tail_bs, w_rest, labels, 1n,
    stk, stk2, locs, mask, d, p, ps, Con{True{}, us}, tw, tout,
    hfs, hm, hsr, hlm, hfl, hc_rest, hw, (Unit{}, hst_r), hd_len_c, hd_le, hp_le, ht, hseen, hdef, hca, q)}

# Main opcode dispatcher: all 29 Em.Opcode constructors
def step.one_op(op: Em.Opcode, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.op{op}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.op{op}, rest}, n), cn, tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{Em.Instr.op{op}, rest}, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{Em.Instr.op{op}, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.op{op}, rest}, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.op{op}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    C.Op.instr(Lo.Low.op(op)), rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match op:
    case Em.Opcode.unreachable{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +cs = Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr)
      +hc_op = code_span.pure.fst(o => Ob.Emit.op(Em.Opcode.unreachable{}, ctx, d, o), Xe.pure.op(Em.Opcode.unreachable{}, ctx, d),
        Xe.Code.bytes(rest, ctx, 0, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      Inr{Inl{(Op.step.op.unreachable(e, rs, xb, bits, ctx, d, cs, hc_op), (ws, {==}))}}
    case Em.Opcode.return{}:
      match rest vs htyp:
        case Nil{} Con{+b, +us} ht:
          pop1_any(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.return{}, Nil{}, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, b, us, hst,
            v => r_stk => estk => hv => _ =>
              step.one_op.ret(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, tail_bs, w_rest, labels,
                d, stk, locs, mask, b, tw, tout, v, r_stk, estk, hv, hfs, hr8, hp_reg, hsr, hstk, hd_len, ht, hc))
        case Nil{} Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.return{}, Nil{}, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{+rx, +rxs} _ ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.return{}, Con{rx, rxs}, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout,
            Equal.trans(Maybe<&2, T.Out>, None{}, T.As.typed(Lo.Low.code(Con{Em.Instr.op{Em.Opcode.return{}}, Con{rx, rxs}}, n), cn, tw, vs), Some{tout},
              Equal.sym(Maybe<&2, T.Out>, T.As.typed(Lo.Low.code(Con{Em.Instr.op{Em.Opcode.return{}}, Con{rx, rxs}}, n), cn, tw, vs), None{}, low_code.return_rest(rx, rxs, n, cn, tw, vs)), ht))
    case Em.Opcode.select{}:
      match vs htyp:
        case Con{False{}, Con{True{}, Con{True{}, +us}}} ht:
          pop3_sel(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            vx => vy => wc => r3 => estk => hvx => hvy => hst_r =>
              step.one_op.select(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, locs, mask, us, tw, tout, vx, vy, wc, r3, estk, hvx, hvy, hst_r,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, Nil{}}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, Con{False{}, _}}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.select{None{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.add{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.bin64_wrap(1, XS.AluOp.add{}, Sx.Wasm.Binop.add{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Word.add(64n, wa, wb), XW.Flags.add(64n, wa, wb, Word.add(64n, wa, wb)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.add, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.sub{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.bin64_wrap(41, XS.AluOp.sub{}, Sx.Wasm.Binop.sub{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Word.sub(64n, wa, wb), XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.sub, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.mul{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.mul64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, r2, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.div{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.div_wrap(False{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, r2, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.div{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.rem{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.div_wrap(True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, r2, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.rem{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.and{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.bin64_wrap(33, XS.AluOp.and{}, Sx.Wasm.Binop.and{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Word.and(64n, wa, wb), XW.Flags.logic(64n, Word.and(64n, wa, wb)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.and, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.or{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.bin64_wrap(9, XS.AluOp.or{}, Sx.Wasm.Binop.or{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Word.or(64n, wa, wb), XW.Flags.logic(64n, Word.or(64n, wa, wb)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.or, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.xor{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.bin64_wrap(49, XS.AluOp.xor{}, Sx.Wasm.Binop.xor{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Word.xor(64n, wa, wb), XW.Flags.logic(64n, Word.xor(64n, wa, wb)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.xor, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.shl{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.shift64(4, XS.ShiftOp.shl{}, Sx.Wasm.Binop.shl{}, False{}, False{}, True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, WmI.Int.shl(64n, wa, wb), r2, locs, mask, us, tw, tout, estk,
                {==}, {==}, shift64.shl(wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.shr{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.shift64(5, XS.ShiftOp.shr{}, Sx.Wasm.Binop.shr{False{}}, True{}, False{}, True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, WmI.Int.shr_u(64n, wa, wb), r2, locs, mask, us, tw, tout, estk,
                {==}, {==}, shift64.shr(wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.eq{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.cmp64_wrap(148, XW.Cond.e{}, Sx.Wasm.Relop.eq{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Cmp.is_eq(Word.cmp(64n, wa, wb)), r2, locs, mask, us, tw, tout, estk,
                dec.setcc.e, cond.e.sub64(wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.lt{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.cmp64_wrap(146, XW.Cond.b{}, Sx.Wasm.Relop.lt{False{}}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Cmp.is_lt(Word.cmp(64n, wa, wb)), r2, locs, mask, us, tw, tout, estk,
                dec.setcc.b, X.cond.b.sub(64n, wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.ge{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.cmp64_wrap(147, XW.Cond.ae{}, Sx.Wasm.Relop.ge{False{}}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, Cmp.is_ge(Word.cmp(64n, wa, wb)), r2, locs, mask, us, tw, tout, estk,
                dec.setcc.ae, cond.ae.sub64(wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.ge_s{}:
      match vs htyp:
        case Con{True{}, Con{True{}, +us}} ht:
          pop2_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => wb => r2 => estk => hst_r =>
              step.one_op.cmp64_wrap(157, XW.Cond.ge{}, Sx.Wasm.Relop.ge{True{}}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, wb, WmI.Int.is_ge_s(64n, wa, wb), r2, locs, mask, us, tw, tout, estk,
                dec.setcc.ge, cond.ge.sub(wa, wb), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, Con{False{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{True{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.eqz{}:
      match vs htyp:
        case Con{True{}, +us} ht:
          pop1_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => r1 => estk => hst_r =>
              step.one_op.eqz64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, r1, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.add32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.bin32_wrap(1, XS.AluOp.add{}, Sx.Wasm.Binop.add{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.add(U32{xa_w}, U32{xb_w}), XW.Flags.add(32n, xa_w, xb_w, Word.add(32n, xa_w, xb_w)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.add, {==}, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.sub32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.bin32_wrap(41, XS.AluOp.sub{}, Sx.Wasm.Binop.sub{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.sub(U32{xa_w}, U32{xb_w}), XW.Flags.sub(32n, xa_w, xb_w, Word.sub(32n, xa_w, xb_w)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.sub, {==}, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.mul32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.mul32(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, r2, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.and32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.bin32_wrap(33, XS.AluOp.and{}, Sx.Wasm.Binop.and{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.and(U32{xa_w}, U32{xb_w}), XW.Flags.logic(32n, Word.and(32n, xa_w, xb_w)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.and, {==}, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.or32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.bin32_wrap(9, XS.AluOp.or{}, Sx.Wasm.Binop.or{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.or(U32{xa_w}, U32{xb_w}), XW.Flags.logic(32n, Word.or(32n, xa_w, xb_w)),
                r2, locs, mask, us, tw, tout, estk, dec.alu.or, {==}, {==}, {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.shl32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.shift32(4, XS.ShiftOp.shl{}, Sx.Wasm.Binop.shl{}, False{}, False{}, True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.shln(U32{xa_w}, U32.to_nat(U32.and(U32{xb_w}, 31))), r2, locs, mask, us, tw, tout, estk,
                {==}, {==}, shift32.shl(xa_w, xb_w), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.shr32{}:
      match vs htyp:
        case Con{False{}, Con{False{}, +us}} ht:
          pop2_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => xb_w => r2 => estk => hst_r =>
              step.one_op.shift32(5, XS.ShiftOp.shr{}, Sx.Wasm.Binop.shr{False{}}, True{}, False{}, True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, xb_w, U32.shrn(U32{xa_w}, U32.to_nat(U32.and(U32{xb_w}, 31))), r2, locs, mask, us, tw, tout, estk,
                {==}, {==}, shift32.shr(xa_w, xb_w), {==}, hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Nil{}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, Con{True{}, _}} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.eqz32{}:
      match vs htyp:
        case Con{False{}, +us} ht:
          pop1_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => r1 => estk => hst_r =>
              step.one_op.eqz32(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, r1, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.wrap{}:
      match vs htyp:
        case Con{True{}, +us} ht:
          pop1_i64(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            wa => r1 => estk => hst_r =>
              step.one_op.wrap(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, wa, r1, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{False{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.extend{}:
      match vs htyp:
        case Con{False{}, +us} ht:
          pop1_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => r1 => estk => hst_r =>
              step.one_op.extend(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, r1, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
    case Em.Opcode.extend_s{}:
      match vs htyp:
        case Con{False{}, +us} ht:
          pop1_i32(PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst,
            xa_w => r1 => estk => hst_r =>
              step.one_op.extend_s(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
                rest, tail_bs, w_rest, labels, d, p, ps, stk, xa_w, r1, locs, mask, us, tw, tout, estk,
                hfs, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst_r, hd_len, hd_le, hp_le, ht, hseen, hdef, hca, hc))
        case Nil{} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)
        case Con{True{}, _} ht:
          K.none.some(T.Out, PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{True{}}, Sx.Wasm.Numtype.i32{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht)

# ---------------------------------------------------------------------------
# 3. Section 3A: Typed locals/globals, StepNext, StepRes & lifters
# ---------------------------------------------------------------------------

def AllTyped(xs: List<&2, Sx.Wasm.Value>, +w: Bool) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{v, rest}: K.P2(Wd.ValTyped(v, w), AllTyped(rest, w))

def cn.g(n: V.Cn) -> Nat:
  match n:
    case V.Cn{_, _, _, _, _, g, _}: g

def reg_seen.to_lt(+i: U32, cn: V.Cn, h: {T.Reg.seen(i, cn) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(i), cn.g(cn)) == True{} : Bool}:
  match cn h:
    case V.Cn{_, _, _, _, _, _, _} h0: h0

def nat.lt_le_lt(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_lt(a, b) == True{} : Bool},
  hbc: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c hab hbc:
    case 0n 0n _ h _: K.ff({Nat.is_lt(0n, c) == True{} : Bool}, h)
    case 0n 1n+_ 0n _ h: K.ff({False{} == True{} : Bool}, h)
    case 0n 1n+_ 1n+_ _ _: {==}
    case 1n+pa 0n _ h _: K.ff({Nat.is_lt(1n+pa, c) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n _ h: K.ff({False{} == True{} : Bool}, h)
    case 1n+pa 1n+pb 1n+pc h1 h2: nat.lt_le_lt(pa, pb, pc, h1, h2)

def u32.lt8_of_reg_seen(+i: U32, +cn: V.Cn,
  hseen: {T.Reg.seen(i, cn) == True{} : Bool},
  hg: {Nat.is_le(cn.g(cn), 8n) == True{} : Bool}) ->
  {U32.is_lt(i, 8) == True{} : Bool}:
  In.u32.lt.of_nat(i, 8, nat.lt_le_lt(U32.to_nat(i), cn.g(cn), 8n, reg_seen.to_lt(i, cn, hseen), hg))

def nat.sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.lt_zero_contra(-R: Type, n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> R:
  match n h:
    case 0n h0: K.ff(R, h0)
    case 1n+_ h0: K.ff(R, h0)

def nat.lt_sub1(a: Nat, b: Nat,
  hge1: {Nat.is_le(1n, a) == True{} : Bool},
  hlt: {Nat.is_lt(a, 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(a, 1n), b) == True{} : Bool}:
  match a hge1 hlt:
    case 0n h _: K.ff({Nat.is_lt(0n, b) == True{} : Bool}, h)
    case 1n++pa _ h:
      %Equal.sym(Nat, Nat.sub(pa, 0n), pa, nat.sub.zero(pa)) : {Nat.is_lt(_, b) == True{} : Bool}
      h

def wasm_at.of_lt.if(-R: Type, z: Bool, +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +i: U32, +w: Bool, +ez: {U32.is_zero(i) == z : Bool},
  +hlt: {Nat.is_lt(U32.to_nat(i), 1n+List.length(&2, Sx.Wasm.Value, rest)) == True{} : Bool},
  hv: Wd.ValTyped(x, w),
  rec: {Nat.is_lt(U32.to_nat(U32.sub(i, 1)), List.length(&2, Sx.Wasm.Value, rest)) == True{} : Bool} ->
    (@+v: Sx.Wasm.Value -> {Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(i, 1)) == Some{v} : Maybe<&2, Sx.Wasm.Value>} -> Wd.ValTyped(v, w) -> R) -> R,
  k: @+v: Sx.Wasm.Value ->
     {Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(i), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(i, 1))) == Some{v} : Maybe<&2, Sx.Wasm.Value>} ->
     Wd.ValTyped(v, w) -> R) -> R:
  match z:
    case True{}:
      k(x, (%Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(i, 1))) == Some{x} : Maybe<&2, Sx.Wasm.Value>}; {==}), hv)
    case False{}:
      +hge1 = In.u32.to_nat.ge1(i, ez)
      +esub = Op.u32.sub.to_nat(i, 1, hge1)
      +hlt_r: {Nat.is_lt(U32.to_nat(U32.sub(i, 1)), List.length(&2, Sx.Wasm.Value, rest)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(i), 1n), esub) :
          {Nat.is_lt(_, List.length(&2, Sx.Wasm.Value, rest)) == True{} : Bool};
         nat.lt_sub1(U32.to_nat(i), List.length(&2, Sx.Wasm.Value, rest), hge1, hlt))
      rec(hlt_r, v => eat => hvr =>
        k(v, (%Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
          {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(i, 1))) == Some{v} : Maybe<&2, Sx.Wasm.Value>}; eat), hvr))

def wasm_at.of_lt(-R: Type, xs: List<&2, Sx.Wasm.Value>, +i: U32, +w: Bool,
  hlt: {Nat.is_lt(U32.to_nat(i), List.length(&2, Sx.Wasm.Value, xs)) == True{} : Bool},
  ht: AllTyped(xs, w),
  k: @+v: Sx.Wasm.Value -> {Ex.Wasm.at(Sx.Wasm.Value, xs, i) == Some{v} : Maybe<&2, Sx.Wasm.Value>} -> Wd.ValTyped(v, w) -> R) -> R:
  match xs hlt ht:
    case Nil{} h _: nat.lt_zero_contra(R, U32.to_nat(i), h)
    case Con{+x, +rest} h p:
      (hv, hr) = p
      wasm_at.of_lt.if(R, U32.is_zero(i), x, rest, i, w, {==}, h, hv,
        hlt_r => kr => wasm_at.of_lt(R, rest, U32.sub(i, 1), w, hlt_r, hr, kr), k)

def all_typed.put.if(z: Bool, +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +i: U32, +v: Sx.Wasm.Value, +w: Bool,
  hx: Wd.ValTyped(x, w), hv: Wd.ValTyped(v, w), hr: AllTyped(rest, w),
  rec: AllTyped(Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v), w)) ->
  AllTyped(Ex.Wasm.put.if(Sx.Wasm.Value, z, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), w):
  match z:
    case True{}: (hv, hr)
    case False{}: (hx, rec)

def all_typed.put(xs: List<&2, Sx.Wasm.Value>, +i: U32, +v: Sx.Wasm.Value, +w: Bool,
  ht: AllTyped(xs, w), +hv: Wd.ValTyped(v, w)) ->
  AllTyped(Ex.Wasm.put(Sx.Wasm.Value, xs, i, v), w):
  match xs ht:
    case Nil{} _: Unit{}
    case Con{+x, +rest} p:
      (hx, +hr) = p
      all_typed.put.if(U32.is_zero(i), x, rest, i, v, w, hx, hv, hr, all_typed.put(rest, U32.sub(i, 1), v, w, hr, hv))

def wasm_put.fit.if(z: Bool, +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +idx: U32, +i: U32, +v: Sx.Wasm.Value, +m: U32,
  h0: {U32.is_lt(idx, m) == True{} : Bool}, hr: Op.LocalsFit(U32.inc(idx), rest, m),
  rec: Op.LocalsFit(U32.inc(idx), Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v), m)) ->
  Op.LocalsFit(idx, Ex.Wasm.put.if(Sx.Wasm.Value, z, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), m):
  match z:
    case True{}: (h0, hr)
    case False{}: (h0, rec)

def wasm_put.fit(xs: List<&2, Sx.Wasm.Value>, +idx: U32, +i: U32, +v: Sx.Wasm.Value, +m: U32,
  hf: Op.LocalsFit(idx, xs, m)) ->
  Op.LocalsFit(idx, Ex.Wasm.put(Sx.Wasm.Value, xs, i, v), m):
  match xs hf:
    case Nil{} _: Unit{}
    case Con{+x, +rest} p:
      (h0, +hr) = p
      wasm_put.fit.if(U32.is_zero(i), x, rest, idx, i, v, m, h0, hr, wasm_put.fit(rest, U32.inc(idx), U32.sub(i, 1), v, m, hr))

def pages_ok.of_le(+p: U32, hle: {U32.is_le(p, 65536) == True{} : Bool}) -> XMm.PagesOk(H.W64(0, p)):
  %Equal.sym(Word(64n), XW.U64.of_u32(65536), H.W64(0, 65536), H.extend_u(65536)) :
    {XW.U64.le_u(H.W64(0, p), _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(0, p), H.W64(0, 65536)), W.seq(U32.cmp(0, 0), U32.cmp(p, 65536)), H.cmp(0, p, 0, 65536)) :
    {Cmp.is_le(_) == True{} : Bool}
  hle

def cmp.lt_of_is_lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c h:
    case LT{} _: {==}
    case EQ{} h0: K.ff({EQ{} == LT{} : Cmp}, h0)
    case GT{} h0: K.ff({GT{} == LT{} : Cmp}, h0)

def u64.zero_lt_of_hi_ge(+a: Word(64n), hge: {U32.is_ge(St.Hi(a), 1) == True{} : Bool}) ->
  {XW.U64.lt_u(Word.zero(64n), a) == True{} : Bool}:
  +hlt: {U32.is_lt(0, St.Hi(a)) == True{} : Bool} = Op.u32.lt_le_lt(0, 1, St.Hi(a), {==}, Op.u32.ge.to_le(St.Hi(a), 1, hge))
  +ec: {U32.cmp(0, St.Hi(a)) == LT{} : Cmp} = cmp.lt_of_is_lt(U32.cmp(0, St.Hi(a)), hlt)
  %H.eta(a) : {XW.U64.lt_u(H.W64(0, 0), _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(0, 0), H.W64(St.Hi(a), St.Lo(a))), W.seq(U32.cmp(0, St.Hi(a)), U32.cmp(0, St.Lo(a))), H.cmp(0, 0, St.Hi(a), St.Lo(a))) :
    {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(0, St.Hi(a)), LT{}, ec) : {Cmp.is_lt(W.seq(_, U32.cmp(0, St.Lo(a)))) == True{} : Bool}
  {==}

def cmp.flip_le_of_not_lt(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_le(XMm.cmp.flip(c)) == True{} : Bool}:
  match c h:
    case LT{} h0: K.ft({False{} == True{} : Bool}, h0)
    case EQ{} _: {==}
    case GT{} _: {==}

def u64.zero_le(+a: Word(64n)) -> {XW.U64.le_u(Word.zero(64n), a) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, Word.zero(64n), a), XMm.cmp.flip(Word.cmp(64n, a, Word.zero(64n))), XMm.cmp.swap(64n, Word.zero(64n), a)) :
    {Cmp.is_le(_) == True{} : Bool}
  cmp.flip_le_of_not_lt(Word.cmp(64n, a, Word.zero(64n)), In.word.cmp_zero.not_lt(64n, a))

def frame_stack.rsp_hi_ge1(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx,
  +hfs: Op.FrameStack(rbp, rsp, ctx)) ->
  {U32.is_ge(St.Hi(rsp), 1) == True{} : Bool}:
  (+hal, (+hhi, (_, +ersp))) = hfs
  +h28673: {U32.is_ge(St.Hi(rsp), 28673) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool};
     Op.slot_addr.hi_ge(rbp, Ob.Frame.slots(ctx), hhi))
  Op.u32.le.to_ge(St.Hi(rsp), 1, Op.u32.le.trans(1, 28673, St.Hi(rsp), {==}, Op.u32.ge.to_le(St.Hi(rsp), 28673, h28673)))

def pop_i32_i64(-R: Type, +stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  hst: Wd.StackTyped(stk, Con{True{}, Con{False{}, us}}),
  k: @+wx: Word(32n) -> @+w: Word(64n) -> @+r2: List<&2, Sx.Wasm.Value> ->
     {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>} ->
     Wd.StackTyped(r2, us) -> R) -> R:
  pop1_i64(R, stk, Con{False{}, us}, hst,
    w => r1 => es1 => hs1 =>
      pop1_i32(R, r1, us, hs1,
        wx => r2 => es2 => hst_r =>
          k(wx, w, r2, Equal.trans(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, r1},
            Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}}, es1,
            Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, z => Con{Sx.Wasm.Value.i64{w}, z}, r1, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}, es2)), hst_r)))

def grow_env.lo.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Mc.Env.lo(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.lo(e) : U32}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.lo(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.lo(e) : U32}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.lo(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.lo(e) : U32}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.lo(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.lo(e) : U32}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.lo(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.lo(e) : U32}
      {==}

def grow_env.hi.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Mc.Env.hi(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.hi(e) : U32}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.hi(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.hi(e) : U32}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.hi(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.hi(e) : U32}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.hi(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.hi(e) : U32}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.hi(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.hi(e) : U32}
      {==}

def grow_env.calls.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {env.calls(Ct.Grow.env_next(is_flat, e, p, d)) == env.calls(e) : List<&2, Nat>}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == env.calls(e) : List<&2, Nat>}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == env.calls(e) : List<&2, Nat>}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == env.calls(e) : List<&2, Nat>}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == env.calls(e) : List<&2, Nat>}
      {==}

def grow_env.same.if(gr: Bool, is_flat: Bool, e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) -> EnvSame(e, Ct.Grow.env_next(is_flat, e, p, d)):
  match gr is_flat e egr:
    case True{} False{} Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +dep, +pages, +gs, +calls, +stdin, +stdout, +mode} e0:
      +e1: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, dep, pages, gs, calls, stdin, stdout, mode}
      %Equal.sym(Bool, Ct.Grow.granted(e1, p, d), True{}, e0) :
        EnvSame(e1, Bool.pick(Mc.Env, _, Ct.Env.with_grow(e1, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e1, p, d)), Ct.Env.with_grows(e1, Ct.Grow.grows_next(e1, p, d))))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))
    case True{} True{} Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +dep, +pages, +gs, +calls, +stdin, +stdout, +mode} e0:
      +e1: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, dep, pages, gs, calls, stdin, stdout, mode}
      %Equal.sym(Bool, Ct.Grow.granted(e1, p, d), True{}, e0) :
        EnvSame(e1, Bool.pick(Mc.Env, _, Ct.Env.with_grow(e1, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e1, p, d)), Ct.Env.with_grows(e1, Ct.Grow.grows_next(e1, p, d))))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))
    case False{} False{} Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +dep, +pages, +gs, +calls, +stdin, +stdout, +mode} e0:
      +e1: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, dep, pages, gs, calls, stdin, stdout, mode}
      %Equal.sym(Bool, Ct.Grow.granted(e1, p, d), False{}, e0) :
        EnvSame(e1, Bool.pick(Mc.Env, _, Ct.Env.with_grow(e1, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e1, p, d)), Ct.Env.with_grows(e1, Ct.Grow.grows_next(e1, p, d))))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))
    case False{} True{} Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +dep, +pages, +gs, +calls, +stdin, +stdout, +mode} e0:
      +e1: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, dep, pages, gs, calls, stdin, stdout, mode}
      %Equal.sym(Bool, Ct.Grow.granted(e1, p, d), False{}, e0) :
        EnvSame(e1, Bool.pick(Mc.Env, _, Ct.Env.with_grow(e1, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e1, p, d)), Ct.Env.with_grows(e1, Ct.Grow.grows_next(e1, p, d))))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))

def grow_env.same(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) -> EnvSame(e, Ct.Grow.env_next(is_flat, e, p, d)):
  grow_env.same.if(Ct.Grow.granted(e, p, d), is_flat, e, p, d, {==})

def wasm.w64.eq(u: U32) -> {Ex.Wasm.w64(u) == H.W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}: H.extend_u(U32{w})

def wasm.u32.of_w64(+p: U32) -> {Ex.Wasm.u32(H.W64(0, p)) == p : U32}:
  H.lo.of(0, p)

def wasm.grow32_done.eq(gr: Bool, +is_flat: Bool, +e: Mc.Env, +s: Ex.Wasm.Store,
  +p: U32, +d: U32, +wb: WmM.Wasm.Bytes, +rest: List<&2, Sx.Wasm.Value>,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Ex.Wasm.grow32.done(
     (Ct.Grow.granted(e, p, d), Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)),
     Bool.pick(U32, is_flat, 1, 0), p, U32.add(p, d), None{}, wb, rest) ==
   Ex.Wasm.Plain.ok{
     Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p, d)}, rest},
     Ex.Wasm.Store.with_mem(
       Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
       Bool.pick(U32, is_flat, 1, 0),
       WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(p, d), p)), None{}, wb})} : Ex.Wasm.Plain}:
  match gr:
    case True{}:
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +x = Bool.pick(U32, is_flat, 1, 0)
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ex.Wasm.grow32.done((_, s_gr), x, p, U32.add(p, d), None{}, wb, rest) ==
         Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Bool.pick(U32, _, p, 4294967295)}, rest},
           Ex.Wasm.Store.with_mem(s_gr, x, WmM.Wasm.Mem{False{}, H.W64(0, U32.add(p, d)), None{}, wb})} : Ex.Wasm.Plain}
      Equal.cong(Word(64n), Ex.Wasm.Plain,
        z => Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{p}, rest}, Ex.Wasm.Store.with_mem(s_gr, x, WmM.Wasm.Mem{False{}, z, None{}, wb})},
        Ex.Wasm.w64(U32.add(p, d)), H.W64(0, U32.add(p, d)), wasm.w64.eq(U32.add(p, d)))
    case False{}:
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +x = Bool.pick(U32, is_flat, 1, 0)
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ex.Wasm.grow32.done((_, s_gr), x, p, U32.add(p, d), None{}, wb, rest) ==
         Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Bool.pick(U32, _, p, 4294967295)}, rest},
           Ex.Wasm.Store.with_mem(s_gr, x, WmM.Wasm.Mem{False{}, H.W64(0, p), None{}, wb})} : Ex.Wasm.Plain}
      Equal.cong(Word(64n), Ex.Wasm.Plain,
        z => Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{4294967295}, rest}, Ex.Wasm.Store.with_mem(s_gr, x, WmM.Wasm.Mem{False{}, z, None{}, wb})},
        Ex.Wasm.w64(p), H.W64(0, p), wasm.w64.eq(p))

# Push depth invariant: from d <= p, peak(rest, Depth.set(d+1, p, ps+1)) <= peak0, peak0 < 2^31
def push_depth.ok(+m: U32, +peak0: U32, +d: U32, +p: U32, +ps: U32, +rest: List<&2, Em.Instr>, +stk: List<&2, Sx.Wasm.Value>,
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool}) ->
  K.P2(Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, d),
  K.P2({U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat},
       {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool})):
  +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
  +hmax_le_pk: {U32.is_le(U32.max(U32.inc(d), p), peak0) == True{} : Bool} =
    Op.u32.le.trans(U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), peak0, Wd.depth.peak.mono(rest, s1), hp_le)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, U32.max(U32.inc(d), p), peak0, Wd.u32.max.ge_r(U32.inc(d), p), hmax_le_pk)
  +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk)
  +hd_lt_max: {U32.is_lt(d, 4294967295) == True{} : Bool} =
    Q.lt.trans(d, 2147483648, 4294967295, Op.u32.le_lt_lt(d, peak0, 2147483648, hd_le_pk, hpk_lt), {==})
  +hinc_le_pk: {U32.is_le(U32.inc(d), peak0) == True{} : Bool} =
    Op.u32.le.trans(U32.inc(d), U32.max(U32.inc(d), p), peak0, Wd.u32.max.ge_l(U32.inc(d), p), hmax_le_pk)
  +hd_lt_pk: {U32.is_lt(d, peak0) == True{} : Bool} = u32.inc.le_to_lt(d, peak0, hd_lt_max, hinc_le_pk)
  +hd2_len: {U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk),
      In.u32.inc.to_nat(d, hd_lt_max), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len))
  (slot_ok.of_lt(m, peak0, d, hnc, hlt, hd_lt_pk, hpk_lt), (hd2_len, Wd.u32.max.ge_l(U32.inc(d), p)))

# Full step result types (for step.one_plain — includes AllTyped locals/globals, locals len, InitMask.n <= m)
def StepNext(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out) -> Data:
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, Mc.Env, e2 =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
  Sigma<&2, &2, List<&2, Sx.Wasm.Value>, stk2 =>
  Sigma<&2, &2, List<&2, Sx.Wasm.Value>, locs2 =>
  Sigma<&2, &2, Ex.Wasm.Store, ws2 =>
  Sigma<&2, &2, U32, d2 =>
  Sigma<&2, &2, U32, p2 =>
  Sigma<&2, &2, U32, ps2 =>
  Sigma<&2, &2, List<&2, Bool>, vs2 =>
  Sigma<&2, &2, Wd.InitMask, mask2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 46n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs2, xb2, bits2)),
    K.P2({Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs2}, ws2} : Ex.Wasm.Step},
    K.P2(Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), XE.Regs.rip(rs2)),
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp, 1)),
    K.P2(EnvSame(e, e2),
    K.P2(Wd.StoreRel(e2, xb2, ws2, nf, argc, tab),
    K.P2(AllTyped(Ex.Wasm.Store.globals(ws2), True{}),
    K.P2(Wd.LocalsMatch(xb2, rbp, locs2, mask2, 0),
    K.P2(Op.LocalsFit(0, locs2, m),
    K.P2(AllTyped(locs2, tw),
    K.P2({List.length(&2, Sx.Wasm.Value, locs2) == U32.to_nat(m) : Nat},
    K.P2({U32.is_le(Wd.InitMask.n(mask2), m) == True{} : Bool},
    K.P2(Iv.StackRel(rs2, xb2, rbp, ctx, stk2),
    K.P2(Wd.StackTyped(stk2, vs2),
    K.P2({U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
    K.P2({U32.is_le(d2, p2) == True{} : Bool},
    K.P2({U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
    K.P2({T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
    K.P2({T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
    K.P2({Wd.DefInit(rest, mask2) == True{} : Bool},
    K.P2({Wd.CallArityOk(rest, n, cn) == True{} : Bool},
         Wd.MaskLe(mask, mask2)))))))))))))))))))))))))>>>>>>>>>>>>>

def StepRes(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out) -> Data:
  Either<&2, &2,
    StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout),
    Either<&2, &2,
      PlainTrap(e, rs, xb, bits, fx, ws, wx, w_rest, labels, results, stk, locs),
      PlainRet(e, rs, xb, bits, rbp, fx, ws, wx, w_rest, labels, results, stk, locs, tw)>>

# Lifter 1: PlainRes -> StepRes (zero inversion!)
def lift.plain_to_step(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out,
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  pr: PlainRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout)) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  match pr:
    case Inr{tr}: Inr{tr}
    case Inl{pn}:
      (k, (rs2, (xb2, (bits2, (stk2, (d2, (p2, (ps2, (vs2,
        (hge, (hle, (hsteps, (hw, (hc2, (hp2, (hcm, (hsr2, (hlm2, (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, hca2)))))))))))))))))))))))))) = pn
      Inl{(k, (e, (rs2, (xb2, (bits2, (stk2, (locs, (ws, (d2, (p2, (ps2, (vs2, (mask,
        (hge, (hle, (hsteps, (hw, (hc2, (hp2, (hcm, (env_same.refl(e), (hsr2, (hgl_t,
        (hlm2, (hfl, (hloc_t, (hloc_len, (hmn_le, (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.refl(mask))))))))))))))))))))))))))))))))))))))}

# Lifter 2: Op.OpOk -> StepNext (for push, get, reg, load, load8, flat_load)
def lift.step_op_ok(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +bs_x: Bs(), +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +stk2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +d2: U32, +p2: U32, +ps2: U32, +vs2: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x)))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws} : Ex.Wasm.Step},
  +hst2: Wd.StackTyped(stk2, vs2),
  +hd2_len: {U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
  +hd2_le: {U32.is_le(d2, p2) == True{} : Bool},
  +hp2_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  q: Op.OpOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, bs_x, stk2)) ->
  StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  (+hal, (+hhi, _)) = hfs
  (+k, (+rs2, (+xb2, (+bits2, (hge, (hle24, (hsteps, (+erip, (hp2, (+hb, hstk2)))))))))) = q
  +hcm = call_mem.of_below_m1(xb, xb2, rbp, m, hhi, hm, hb)
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_rest)
  (k, (e, (rs2, (xb2, (bits2, (stk2, (locs, (ws, (d2, (p2, (ps2, (vs2, (mask,
    (hge, (K.le.trans(k, 24n, 46n, hle24, {==}), (hsteps, (hw, (hc_r2, (hp2, (hcm, (env_same.refl(e),
      (Wd.store_rel.below(e, xb, xb2, Iv.SlotAddr(rbp, U32.inc(m)), ws, nf, argc, tab, hsr, hb),
      (hgl_t,
      (Wd.locals_match.below(xb, xb2, rbp, m, locs, mask, 0, hal, hhi, Q.lt.trans(m, 4294967294, 4294967295, hm, {==}), hfl, hlm, hb),
      (hfl, (hloc_t, (hloc_len, (hmn_le, (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.refl(mask))))))))))))))))))))))))))))))))))))))

# Lifter 3: In.StoreLocalOk (on GhostLocals) -> StepNext (for set and tee)
def lift.store_local(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +bs_x: Bs(), +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +i: U32, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>, +stk2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +d2: U32, +p2: U32, +ps2: U32, +vs2: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hi_lt_m: {U32.is_lt(i, m) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hv: Wd.ValTyped(v, tw),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x)))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, ws} : Ex.Wasm.Step},
  +hst2: Wd.StackTyped(stk2, vs2),
  +hd2_len: {U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
  +hd2_le: {U32.is_le(d2, p2) == True{} : Bool},
  +hp2_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, Wd.InitMask.set(mask, i)) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  q: In.StoreLocalOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, bs_x, i, Wd.GhostLocals(xb, rbp, locs, mask, 0), v, stk2)) ->
  StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  (+k, (+rs2, (+xb2, (hge, (hle4, (hsteps, (+erip, (hp2, (+hb1, (hloc_rel2, hstk2)))))))))) = q
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool} = Q.lt.trans(m, 4294967294, 4294967295, hm, {==})
  +hmn_lt: {U32.is_lt(Wd.InitMask.n(mask), 4294967295) == True{} : Bool} = Op.u32.le_lt_lt(Wd.InitMask.n(mask), m, 4294967295, hmn_le, hm_nc)
  +locs2 = Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)
  +mask2 = Wd.InitMask.set(mask, i)
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_rest)
  (k, (e, (rs2, (xb2, (bits, (stk2, (locs2, (ws, (d2, (p2, (ps2, (vs2, (mask2,
    (hge, (K.le.trans(k, 4n, 46n, hle4, {==}), (hsteps, (hw, (hc_r2, (hp2,
      (Wd.call_mem.of_below(xb, xb2, Iv.SlotAddr(rbp, 1), hb1),
      (env_same.refl(e),
      (Wd.store_rel.below(e, xb, xb2, Iv.SlotAddr(rbp, 1), ws, nf, argc, tab, hsr, hb1),
      (hgl_t,
      (Wd.locals_match.of_ghost_put(xb, xb2, rbp, locs, mask, 0, i, i, m, v, hmn_lt, hm_nc, {==}, hfl, hloc_rel2),
      (wasm_put.fit(locs, 0, i, v, m, hfl),
      (all_typed.put(locs, i, v, tw, hloc_t, hv),
      (Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, locs2), List.length(&2, Sx.Wasm.Value, locs), U32.to_nat(m), Wd.wasm_put.len(Sx.Wasm.Value, locs, i, v), hloc_len),
      (Wd.init_mask.set_n_le(mask, i, m, hmn_le, hi_lt_m, hm_nc),
      (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.set(mask, i, hmn_lt))))))))))))))))))))))))))))))))))))))

# Lifter 4: In.StoreRegOk -> StepNext (for reg_set{i})
def lift.store_reg(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +bs_x: Bs(), +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +i: U32, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>, +stk2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +d2: U32, +p2: U32, +ps2: U32, +vs2: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hi8: {U32.is_lt(i, 8) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hsf2: Op.SpillsFit(Ob.Ctx{m, Ob.Spills.of(peak0)}, d2),
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hv: Wd.ValTyped(v, True{}),
  +hstk_r: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk2),
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x)))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs},
          Ex.Wasm.Store.with_globals(ws, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(ws), i, v))} : Ex.Wasm.Step},
  +hst2: Wd.StackTyped(stk2, vs2),
  +hd2_len: {U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
  +hd2_le: {U32.is_le(d2, p2) == True{} : Bool},
  +hp2_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  q: In.StoreRegOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, bs_x, i, v, stk2)) ->
  StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  (+hal, (+hhi, (_, +ersp))) = hfs
  (+k, (+rs2, (hge, (hle3, (hsteps, (+erip, (hp2, heq_regs))))))) = q
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +xb2 = St.Bytes.store64(xb, H.W64(256, U32.shln(i, 3n)), St.Val64(v))
  +gs2 = Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(ws), i, v)
  +ws2 = Ex.Wasm.Store.with_globals(ws, gs2)
  +hcm0 = Wd.call_mem.of_glob(xb, Word.zero(64n), i, St.Val64(v), hi8)
  +hcm1 = Wd.call_mem.of_glob(xb, Iv.SlotAddr(rbp, 1), i, St.Val64(v), hi8)
  +hlt_rsp = u64.zero_lt_of_hi_ge(rsp, frame_stack.rsp_hi_ge1(rbp, rsp, ctx, hfs))
  +hlen_d2: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk2), U32.to_nat(d2)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d2), List.length(&2, Sx.Wasm.Value, stk2), hd2_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk2), _) == True{} : Bool};
     K.le.refl(List.length(&2, Sx.Wasm.Value, stk2)))
  +habove = Op.above_spill.of_lt_rsp(Word.zero(64n), rbp, rsp, ctx, d2, stk2, hhi, ersp, hlt_rsp, hsf2, hlen_d2)
  +hstk_r1 = Op.stack_rel.of_regs(rs, rs2, xb, rbp, ctx, stk2, heq_regs, hstk_r)
  +hstk2 = Wd.call_mem.stack_rel(rs2, xb, xb2, Word.zero(64n), rbp, ctx, stk2, hal, hhi, habove, hcm0, hstk_r1)
  +hlm2 = Wd.locals_match.call_mem(xb, xb2, Word.zero(64n), rbp, m, locs, mask, 0, hal, hhi, Q.lt.trans(m, 4294967294, 4294967295, hm, {==}), u64.zero_le(Iv.SlotAddr(rbp, U32.inc(m))), hfl, hlm, hcm0)
  +hgl_t2: AllTyped(Ex.Wasm.Store.globals(ws2), True{}) =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(ws2), gs2, Wd.store_with_globals.globals(ws, gs2)) : AllTyped(_, True{});
     all_typed.put(Ex.Wasm.Store.globals(ws), i, v, True{}, hgl_t, hv))
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_rest)
  (k, (e, (rs2, (xb2, (bits, (stk2, (locs, (ws2, (d2, (p2, (ps2, (vs2, (mask,
    (hge, (K.le.trans(k, 3n, 46n, hle3, {==}), (hsteps, (hw, (hc_r2, (hp2, (hcm1, (env_same.refl(e),
      (Wd.store_rel.glob_put(e, xb, ws, nf, argc, tab, i, v, hi8, hsr),
      (hgl_t2, (hlm2, (hfl, (hloc_t, (hloc_len, (hmn_le, (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.refl(mask))))))))))))))))))))))))))))))))))))))

# Lifter 5: In.MemStoreOk -> StepNext (for store{off}, store8{}, flat_store{})
def lift.mem_store(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +xb2: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store, +ws2: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +bs_x: Bs(), +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +stk2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +d2: U32, +p2: U32, +ps2: U32, +vs2: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hsf2: Op.SpillsFit(Ob.Ctx{m, Ob.Spills.of(peak0)}, d2),
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hcm0: Wd.CallMemEq(xb, xb2, Word.zero(64n)),
  +hcm1: Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp, 1)),
  +hsr2: Wd.StoreRel(e, xb2, ws2, nf, argc, tab),
  +egl2: {Ex.Wasm.Store.globals(ws2) == Ex.Wasm.Store.globals(ws) : List<&2, Sx.Wasm.Value>},
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x)))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, stk2, locs}, ws2} : Ex.Wasm.Step},
  +hst2: Wd.StackTyped(stk2, vs2),
  +hd2_len: {U32.to_nat(d2) == List.length(&2, Sx.Wasm.Value, stk2) : Nat},
  +hd2_le: {U32.is_le(d2, p2) == True{} : Bool},
  +hp2_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d2, p2, ps2})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  q: In.MemStoreOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, bs_x, xb2, stk2)) ->
  StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, stk, locs, mask, tw, tout):
  (+hal, (+hhi, (_, +ersp))) = hfs
  (+k, (+rs2, (hge, (hle6, (hsteps, (+erip, (hp2, hstk_old))))))) = q
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hlt_rsp = u64.zero_lt_of_hi_ge(rsp, frame_stack.rsp_hi_ge1(rbp, rsp, ctx, hfs))
  +hlen_d2: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk2), U32.to_nat(d2)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d2), List.length(&2, Sx.Wasm.Value, stk2), hd2_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk2), _) == True{} : Bool};
     K.le.refl(List.length(&2, Sx.Wasm.Value, stk2)))
  +habove = Op.above_spill.of_lt_rsp(Word.zero(64n), rbp, rsp, ctx, d2, stk2, hhi, ersp, hlt_rsp, hsf2, hlen_d2)
  +hstk2 = Wd.call_mem.stack_rel(rs2, xb, xb2, Word.zero(64n), rbp, ctx, stk2, hal, hhi, habove, hcm0, hstk_old)
  +hlm2 = Wd.locals_match.call_mem(xb, xb2, Word.zero(64n), rbp, m, locs, mask, 0, hal, hhi, Q.lt.trans(m, 4294967294, 4294967295, hm, {==}), u64.zero_le(Iv.SlotAddr(rbp, U32.inc(m))), hfl, hlm, hcm0)
  +hgl_t2: AllTyped(Ex.Wasm.Store.globals(ws2), True{}) =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(ws2), Ex.Wasm.Store.globals(ws), egl2) : AllTyped(_, True{}); hgl_t)
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_x))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d2, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_rest)
  (k, (e, (rs2, (xb2, (bits, (stk2, (locs, (ws2, (d2, (p2, (ps2, (vs2, (mask,
    (hge, (K.le.trans(k, 6n, 46n, hle6, {==}), (hsteps, (hw, (hc_r2, (hp2, (hcm1, (env_same.refl(e),
      (hsr2, (hgl_t2, (hlm2, (hfl, (hloc_t, (hloc_len, (hmn_le, (hstk2, (hst2, (hd2_len, (hd2_le, (hp2_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.refl(mask))))))))))))))))))))))))))))))))))))))

# Lifter 6: Ct.GrowInstrOk -> StepNext (for grow{} and flat_grow{})
def lift.grow(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d_stk: U32, +p_dep: U32, +ps: U32, +dg: U32, +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(ws) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(ws) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(ws), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hst_r: Wd.StackTyped(r1, us),
  +hd_len: {U32.to_nat(d_stk) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat},
  +hd_le: {U32.is_le(d_stk, p_dep) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d_stk, p_dep, ps})), peak0) == True{} : Bool},
  +htyp2: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen2: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef2: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca2: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc_rest: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d_stk, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Ct.Grow.instr_bs(is_flat, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d_stk, 1)))))),
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{wx, w_rest}, labels, results, Con{Sx.Wasm.Value.i32{dg}, r1}, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, results, Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, Bool.pick(U32, is_flat, p1, p0), dg)}, r1}, locs},
          Ex.Wasm.Store.with_mem(
            Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), dg),
              Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws),
            Bool.pick(U32, is_flat, 1, 0),
            WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, Ct.Grow.granted(e, Bool.pick(U32, is_flat, p1, p0), dg),
              U32.add(Bool.pick(U32, is_flat, p1, p0), dg), Bool.pick(U32, is_flat, p1, p0))), None{},
              Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)})} : Ex.Wasm.Step},
  q: Ct.GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d_stk, 1), Bool.pick(U32, is_flat, p1, p0), dg, r1)) ->
  StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, wx, rest, tail_bs, w_rest, labels, results, Con{Sx.Wasm.Value.i32{dg}, r1}, locs, mask, tw, tout):
  (+hal, (+hhi, _)) = hfs
  (+k, (+rs2, (+xb2, (+bits2, (hge, (hle46, (hsteps, (+erip, (hp2, (+hrel, hstk2)))))))))) = q
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +p = Bool.pick(U32, is_flat, p1, p0)
  +gr = Ct.Grow.granted(e, p, dg)
  +e2 = Ct.Grow.env_next(is_flat, e, p, dg)
  +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws)
  +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(p, dg), p)), None{}, Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)}
  +ws2 = Ex.Wasm.Store.with_mem(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new)
  +hcm_m1 = Wd.call_mem.of_grow_rel(is_flat, e, xb, xb2, p, dg, Iv.SlotAddr(rbp, U32.inc(m)), hrel)
  +hcm1 = Wd.call_mem.widen(xb, xb2, Iv.SlotAddr(rbp, U32.inc(m)), Iv.SlotAddr(rbp, 1), slot_addr.m1_le_1(rbp, m, hhi, hm), hcm_m1)
  +hsr2 = Wd.store_rel.grow.go(gr, is_flat, e, xb, xb2, Iv.SlotAddr(rbp, U32.inc(m)), ws, nf, argc, tab,
    p0, p1, wb0, wb1, dg, em, ep0, ep1, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, {==}, hrel)
  +egl2: {Ex.Wasm.Store.globals(ws2) == Ex.Wasm.Store.globals(ws) : List<&2, Sx.Wasm.Value>} =
    Equal.trans(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(ws2), Ex.Wasm.Store.globals(s_gr), Ex.Wasm.Store.globals(ws),
      Wd.store_with_mem.globals(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new),
      Wd.pick_with_grows.globals(Ct.Grow.in_lim(e, p, dg), ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)))
  +hgl_t2: AllTyped(Ex.Wasm.Store.globals(ws2), True{}) =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(ws2), Ex.Wasm.Store.globals(ws), egl2) : AllTyped(_, True{}); hgl_t)
  +hlm2 = Wd.locals_match.call_mem(xb, xb2, Iv.SlotAddr(rbp, U32.inc(m)), rbp, m, locs, mask, 0, hal, hhi,
    Q.lt.trans(m, 4294967294, 4294967295, hm, {==}), Op.u64.le.refl(Iv.SlotAddr(rbp, U32.inc(m))), hfl, hlm, hcm_m1)
  +hc_r_e2 = Ct.grow_env.code_span(is_flat, e, p, dg, Xe.Code.bytes(rest, ctx, d_stk, n, tail_bs),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Ct.Grow.instr_bs(is_flat, ctx, U32.sub(d_stk, 1))))), hc_rest)
  +hc_r2: Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d_stk, n, tail_bs), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Ct.Grow.instr_bs(is_flat, ctx, U32.sub(d_stk, 1))))), erip) :
      Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d_stk, n, tail_bs), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), _); hc_r_e2)
  +stk2: List<&2, Sx.Wasm.Value> = Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p, dg)}, r1}
  (k, (e2, (rs2, (xb2, (bits2, (stk2, (locs, (ws2, (d_stk, (p_dep, (ps, (Con{False{}, us}, (mask,
    (hge, (hle46, (hsteps, (hw, (hc_r2, (hp2, (hcm1, (grow_env.same(is_flat, e, p, dg),
      (hsr2, (hgl_t2, (hlm2, (hfl, (hloc_t, (hloc_len, (hmn_le, (hstk2, ((Unit{}, hst_r), (hd_len, (hd_le, (hp_le, (htyp2, (hseen2, (hdef2, (hca2, Wd.mask_le.refl(mask))))))))))))))))))))))))))))))))))))))

# ---------------------------------------------------------------------------
# 4. Section 3B: All 20 plain instructions + step.one_plain dispatcher
# ---------------------------------------------------------------------------

def in_env.p0_eq(e: Mc.Env) -> {In.env.p0(e) == Ct.Env.p0(e) : Word(64n)}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def in_env.p1_eq(e: Mc.Env) -> {In.env.p1(e) == Ct.Env.p1(e) : Word(64n)}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def bool.and_fst(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _: {==}
    case False{} h0: K.ff({False{} == True{} : Bool}, h0)

def bool.and_snd(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} h0: h0
    case False{} h0: K.ff({b == True{} : Bool}, h0)

def v_same.eq(a: Bool, b: Bool, h: {V.same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b h:
    case True{} True{} _: {==}
    case False{} False{} _: {==}
    case True{} False{} h0: K.ff({True{} == False{} : Bool}, h0)
    case False{} True{} h0: K.ff({False{} == True{} : Bool}, h0)

def bss.ge64(+bss: U32, h: {U32.is_ge(bss, 1048576) == True{} : Bool}) ->
  {U32.is_le(64, bss) == True{} : Bool}:
  Op.u32.le.trans(64, 1048576, bss, {==}, Op.u32.ge.to_le(bss, 1048576, h))

def slot_val.top_sub1(+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +d: U32, +v: Sx.Wasm.Value, +r1: List<&2, Sx.Wasm.Value>,
  hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat},
  hstk: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r1})) ->
  {Iv.SlotVal(rs, xb, rbp, ctx, U32.sub(d, 1)) == St.Val64(v) : Word(64n)}:
  (+ev_raw, _) = hstk
  +e1: {U32.from_nat(List.length(&2, Sx.Wasm.Value, r1)) == U32.sub(d, 1) : U32} =
    K.p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, r1)) == U32.sub(d, 1) : U32},
      {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool},
      K.p2.snd({U32.to_nat(U32.sub(d, 1)) == List.length(&2, Sx.Wasm.Value, r1) : Nat},
        K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, r1)) == U32.sub(d, 1) : U32},
             {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool}),
        Op.u32.sub1.nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len)))
  %e1 : {Iv.SlotVal(rs, xb, rbp, ctx, _) == St.Val64(v) : Word(64n)}
  ev_raw

def wasm.store_mem0.eq(+ws: Ex.Wasm.Store, +m0: WmM.Wasm.Mem, +m1: WmM.Wasm.Mem,
  em: {Ex.Wasm.Store.mems(ws) == [m0, m1] : List<&2, WmM.Wasm.Mem>}) ->
  {Ex.Wasm.Store.mem(ws, 0) == Some{m0} : Maybe<&2, WmM.Wasm.Mem>}:
  Equal.cong(List<&2, WmM.Wasm.Mem>, Maybe<&2, WmM.Wasm.Mem>,
    ms => Ex.Wasm.at(WmM.Wasm.Mem, ms, 0), Ex.Wasm.Store.mems(ws), [m0, m1], em)

def wasm.store_mem1.eq(+ws: Ex.Wasm.Store, +m0: WmM.Wasm.Mem, +m1: WmM.Wasm.Mem,
  em: {Ex.Wasm.Store.mems(ws) == [m0, m1] : List<&2, WmM.Wasm.Mem>}) ->
  {Ex.Wasm.Store.mem(ws, 1) == Some{m1} : Maybe<&2, WmM.Wasm.Mem>}:
  Equal.cong(List<&2, WmM.Wasm.Mem>, Maybe<&2, WmM.Wasm.Mem>,
    ms => Ex.Wasm.at(WmM.Wasm.Mem, ms, 1), Ex.Wasm.Store.mems(ws), [m0, m1], em)

def wasm.store_grow.eq(in_lim: Bool, +e: Mc.Env, +ws: Ex.Wasm.Store,
  +eg: {Ex.Wasm.Store.grows(ws) == Ct.Env.grows(e) : List<&2, Bool>}) ->
  {Ex.Wasm.Store.grow(in_lim, ws) ==
   (Bool.and(in_lim, Ex.Wasm.grants(Ct.Env.grows(e))),
    Bool.pick(Ex.Wasm.Store, in_lim, Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws)) :
   Bool & Ex.Wasm.Store}:
  match in_lim:
    case True{}:
      %Equal.sym(List<&2, Bool>, Ex.Wasm.Store.grows(ws), Ct.Env.grows(e), eg) :
        {(Ex.Wasm.grants(_), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n))) ==
         (Ex.Wasm.grants(Ct.Env.grows(e)), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n))) : Bool & Ex.Wasm.Store}
      {==}
    case False{}: {==}


def push_depth.slot_ok(+m: U32, +peak0: U32, +d: U32, +p: U32, +ps: U32, +rest: List<&2, Em.Instr>, +stk: List<&2, Sx.Wasm.Value>,
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool}) ->
  Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, d):
  K.p2.fst(Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, d),
    K.P2({U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat},
         {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool}),
    push_depth.ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt))

def push_depth.d2_len(+m: U32, +peak0: U32, +d: U32, +p: U32, +ps: U32, +rest: List<&2, Em.Instr>, +stk: List<&2, Sx.Wasm.Value>,
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat}:
  K.p2.fst({U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat},
    {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool},
    K.p2.snd(Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, d),
      K.P2({U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Sx.Wasm.Value, stk) : Nat},
           {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool}),
      push_depth.ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)))

def push_depth.d2_le(+m: U32, +peak0: U32, +d: U32, +p: U32, +ps: U32, +rest: List<&2, Em.Instr>, +stk: List<&2, Sx.Wasm.Value>,
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool}) ->
  {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool}:
  Wd.u32.max.ge_l(U32.inc(d), p)

def stack_rel.tail(+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +v: Sx.Wasm.Value, +r1: List<&2, Sx.Wasm.Value>, h: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r1})) ->
  Iv.StackRel(rs, xb, rbp, ctx, r1):
  (_, hr) = h
  hr

def code_span.app.fst(+bs: Bs(), +bs1: Bs(), +bs2: Bs(), e: {bs == K.app(Word(8n), bs1, bs2) : Bs()},
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  hc: Mc.CodeSpan(bs, bss, lo, hi, m0, va)) -> Mc.CodeSpan(bs1, bss, lo, hi, m0, va):
  K.p2.fst(Mc.CodeSpan(bs1, bss, lo, hi, m0, va),
    Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))),
    Op.code_span.app(bs, bs1, bs2, e, bss, lo, hi, m0, va, hc))

def code_span.app.snd(+bs: Bs(), +bs1: Bs(), +bs2: Bs(), e: {bs == K.app(Word(8n), bs1, bs2) : Bs()},
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  hc: Mc.CodeSpan(bs, bss, lo, hi, m0, va)) ->
  Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))):
  K.p2.snd(Mc.CodeSpan(bs1, bss, lo, hi, m0, va),
    Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))),
    Op.code_span.app(bs, bs1, bs2, e, bss, lo, hi, m0, va, hc))

# 4A. Constant push instructions: i64, mask, i32, push_imm64 (ctor/lab/ref), kind
def step.plain.i64(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +hi: U32, +lo: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Push.with(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo)))
  +hc_x = code_span.pure.fst(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +q = In.step.instr.i64(e, rs, xb, bits, ctx, d, rsp, rbp, hi, lo, stk, hd_len, hfs, hok, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, bs_x, rest, tail_bs, w_rest, labels, 1n,
    stk, Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{True{}, vs}, tw, tout,
    hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, {==}, (Unit{}, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.mask(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +mk: Em.Mask, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Push.with(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(mk))}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), +r0 => Xe.pure.mask(mk, r0)))
  +hc_x = code_span.pure.fst(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), +r0 => Xe.pure.mask(mk, r0)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(mk, r0, o1), +r0 => Xe.pure.mask(mk, r0)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +q = In.step.instr.mask(e, rs, xb, bits, ctx, d, rsp, rbp, mk, stk, hd_len, hfs, hok, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(mk))}}, bs_x, rest, tail_bs, w_rest, labels, 1n,
    stk, Con{Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(mk))}, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{True{}, vs}, tw, tout,
    hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, {==}, (Unit{}, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.i32(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +x0: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Push.with(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x0}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), +r0 => Xe.pure.imm32(r0, x0)))
  +hc_x = code_span.pure.fst(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), +r0 => Xe.pure.imm32(r0, x0)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x0, o1), +r0 => Xe.pure.imm32(r0, x0)), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +q = In.step.instr.i32(e, rs, xb, bits, ctx, d, rsp, rbp, x0, stk, hd_len, hfs, hok, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x0}}, bs_x, rest, tail_bs, w_rest, labels, 1n,
    stk, Con{Sx.Wasm.Value.i32{x0}, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{False{}, vs}, tw, tout,
    hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, {==}, (Unit{}, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.push_imm64(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +hi: U32, +lo: U32, +lo_w: U32, +elo: {lo_w == lo : U32},
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Push.bytes(Ob.Ctx{m, Ob.Spills.of(peak0)}, d,
    +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(hi, s)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo_w)}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi)))
  +r_bs = Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs)
  +hc_x = code_span.app.fst(
    Xe.Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(hi, s)))), r_bs),
    bs_x, r_bs, In.push_bytes.imm64(ctx, d, lo, hi, r_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.app.snd(
    Xe.Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(hi, s)))), r_bs),
    bs_x, r_bs, In.push_bytes.imm64(ctx, d, lo, hi, r_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +q = In.step.push_imm64(e, rs, xb, bits, ctx, d, rsp, rbp, hi, lo, stk, hd_len, hfs, hok, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo_w)}}, w_rest}, labels, 1n, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}, locs}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(U32, lo_w, lo, elo) : {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{Sx.Wasm.Value.i64{H.W64(hi, _)}, stk}, locs}, ws} ==
             Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}, locs}, ws} : Ex.Wasm.Step}; {==})
  Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo_w)}}, bs_x, rest, tail_bs, w_rest, labels, 1n,
    stk, Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{True{}, vs}, tw, tout,
    hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (Unit{}, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.kind(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +lo: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Push.bytes(Ob.Ctx{m, Ob.Spills.of(peak0)}, d,
    +r0 => s => Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, lo)}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo)))
  +r_bs = Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs)
  +hc_x = code_span.app.fst(
    Xe.Push.bytes(ctx, d, +r0 => s => Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))), r_bs),
    bs_x, r_bs, In.push_bytes.imm32(ctx, d, lo, r_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.app.snd(
    Xe.Push.bytes(ctx, d, +r0 => s => Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))), r_bs),
    bs_x, r_bs, In.push_bytes.imm32(ctx, d, lo, r_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +q = In.step.push_imm32_i64(e, rs, xb, bits, ctx, d, rsp, rbp, lo, stk, hd_len, hfs, hok, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, lo)}}, bs_x, rest, tail_bs, w_rest, labels, 1n,
    stk, Con{Sx.Wasm.Value.i64{H.W64(0, lo)}, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{True{}, vs}, tw, tout,
    hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, {==}, (Unit{}, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)}

# 4B. Local & global instructions: get, set, tee, reg, reg_set
def step.plain.get(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +i: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hi_lt_nat: {Nat.is_lt(U32.to_nat(i), U32.to_nat(m)) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hhas: {Wd.InitMask.has(mask, i) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Push.with(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.local_get{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool} = Q.lt.trans(m, 4294967294, 4294967295, hm, {==})
  +hlt_len: {Nat.is_lt(U32.to_nat(i), List.length(&2, Sx.Wasm.Value, locs)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, locs), U32.to_nat(m), hloc_len) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}; hi_lt_nat)
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i))))
  +hc_x = code_span.pure.fst(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i))), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i))), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  wasm_at.of_lt(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.local_get{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout),
    locs, i, tw, hlt_len, hloc_t,
    +v => +eat => hv =>
      +eat_g: {Ex.Wasm.at(Sx.Wasm.Value, Wd.GhostLocals(xb, rbp, locs, mask, 0), i) == Some{v} : Maybe<&2, Sx.Wasm.Value>} =
        Equal.trans(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Wd.GhostLocals(xb, rbp, locs, mask, 0), i),
          Ex.Wasm.at(Sx.Wasm.Value, locs, i), Some{v},
          Wd.ghost_locals.at(xb, rbp, locs, mask, 0, i, i, m, hm_nc, {==}, hhas, hfl), eat)
      +q = In.step.instr.get(e, rs, xb, bits, ctx, d, rsp, rbp, i, Wd.GhostLocals(xb, rbp, locs, mask, 0), v, stk,
        hd_len, hm_nc, hfs, hok, Wd.ghost_locals.fit(xb, rbp, locs, mask, 0, m, hfl),
        Wd.ghost_locals.rel(xb, rbp, locs, mask, 0, hlm), eat_g, hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{i}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{v, stk}, locs}, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, locs, i), Some{v}, eat) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{Maybe.default(&2, Sx.Wasm.Value, _, Sx.Wasm.Value.i32{0}), stk}, locs}, ws} ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{v, stk}, locs}, ws} : Ex.Wasm.Step}; {==})
      Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.local_get{i}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, Con{v, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{tw, vs}, tw, tout,
        hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (hv, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)})

def step.plain.set(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +i: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{v, r1} : List<&2, Sx.Wasm.Value>},
  +hv: Wd.ValTyped(v, tw), +hst_r: Wd.StackTyped(r1, us),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hi_lt_nat: {Nat.is_lt(U32.to_nat(i), U32.to_nat(m)) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, Wd.InitMask.set(mask, i)) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.local(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), i, o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.local_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +a = U32.sub(d, 1)
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool} = Q.lt.trans(m, 4294967294, 4294967295, hm, {==})
  +hi_lt_m: {U32.is_lt(i, m) == True{} : Bool} = In.u32.lt.of_nat(i, m, hi_lt_nat)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +ha_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
  +ha_le_p: {U32.is_le(a, p) == True{} : Bool} =
    Op.u32.le.trans(a, d, p, Wd.u32.lt.to_le(a, d, u32.sub1.lt(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)), hd_le)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{a, p, Ob.Ps.inc(ps)})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{a, p, Ob.Ps.inc(ps)}), hp_le)
  +ha_le_pk: {U32.is_le(a, peak0) == True{} : Bool} = Op.u32.le.trans(a, p, peak0, ha_le_p, hp_le_pk)
  +hsf_a = Wd.spills_fit.of_le(m, peak0, a, hnc, hlt, ha_le_pk)
  +hlen_a: {Nat.is_le(List.length(&2, Sx.Wasm.Value, r1), U32.to_nat(a)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, r1), ha_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, r1), _) == True{} : Bool};
     K.le.refl(List.length(&2, Sx.Wasm.Value, r1)))
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hstk_r = stack_rel.tail(rs, xb, rbp, ctx, v, r1, hstk1)
  +ev_slot = slot_val.top_sub1(rs, xb, rbp, ctx, d, v, r1, hd_len1, hstk1)
  +bs_x = Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i))
  +hc_x = code_span.pure.fst(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i), Xe.Code.bytes(rest, ctx, a, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i), Xe.Code.bytes(rest, ctx, a, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = In.step.store_local(e, rs, xb, bits, ctx, a, a, i, rsp, rbp,
    Wd.GhostLocals(xb, rbp, locs, mask, 0), v, r1, ev_slot, hi_lt_m, hm_nc, hfs, hsf_a, hlen_a,
    Wd.ghost_locals.fit(xb, rbp, locs, mask, 0, m, hfl), Wd.ghost_locals.rel(xb, rbp, locs, mask, 0, hlm),
    hp_reg, hstk_r, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{i}, w_rest}, labels, 1n, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r1, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{v, r1}, estk) :
      {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{i}, w_rest}, labels, 1n, _, locs}, ws) ==
       Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r1, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, ws} : Ex.Wasm.Step}; {==})
  Inl{lift.store_local(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.local_set{i}, bs_x, rest, tail_bs, w_rest, labels, 1n, i, v, stk, r1, locs, mask, a, p, Ob.Ps.inc(ps), us, tw, tout,
    hi_lt_m, hm, hsr, hgl_t, hfl, hloc_t, hloc_len, hmn_le, hv, hc_rest, hw, hst_r, ha_len, ha_le_p, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.tee(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +i: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{v, r1} : List<&2, Sx.Wasm.Value>},
  +hv: Wd.ValTyped(v, tw), +hst_r: Wd.StackTyped(r1, us),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hi_lt_nat: {Nat.is_lt(U32.to_nat(i), U32.to_nat(m)) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, Wd.InitMask.set(mask, i)) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.local(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), i, o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.local_tee{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +a = U32.sub(d, 1)
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool} = Q.lt.trans(m, 4294967294, 4294967295, hm, {==})
  +hi_lt_m: {U32.is_lt(i, m) == True{} : Bool} = In.u32.lt.of_nat(i, m, hi_lt_nat)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
  +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk)
  +hsf_d = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, hd_le_pk)
  +hlen_d: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), _) == True{} : Bool};
     K.le.refl(List.length(&2, Sx.Wasm.Value, stk)))
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +ev_slot = slot_val.top_sub1(rs, xb, rbp, ctx, d, v, r1, hd_len1, hstk1)
  +bs_x = Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i))
  +hc_x = code_span.pure.fst(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i), Xe.Code.bytes(rest, ctx, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i), Xe.Code.bytes(rest, ctx, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = In.step.store_local(e, rs, xb, bits, ctx, d, a, i, rsp, rbp,
    Wd.GhostLocals(xb, rbp, locs, mask, 0), v, stk, ev_slot, hi_lt_m, hm_nc, hfs, hsf_d, hlen_d,
    Wd.ghost_locals.fit(xb, rbp, locs, mask, 0, m, hfl), Wd.ghost_locals.rel(xb, rbp, locs, mask, 0, hlm),
    hp_reg, hstk, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_tee{i}, w_rest}, labels, 1n, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, stk, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, ws} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{v, r1}, estk) :
      {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_tee{i}, w_rest}, labels, 1n, _, locs}, ws) ==
       Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, _, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, ws} : Ex.Wasm.Step}; {==})
  +hst2: Wd.StackTyped(stk, Con{tw, us}) =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{v, r1}, estk) : Wd.StackTyped(_, Con{tw, us}); (hv, hst_r))
  Inl{lift.store_local(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.local_tee{i}, bs_x, rest, tail_bs, w_rest, labels, 1n, i, v, stk, stk, locs, mask, d, p, ps, Con{tw, us}, tw, tout,
    hi_lt_m, hm, hsr, hgl_t, hfl, hloc_t, hloc_len, hmn_le, hv, hc_rest, hw, hst2, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, q)}

def step.plain.reg(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +i: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hg_cn: {Nat.is_le(cn.g(cn), 8n) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk), +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs}) == Some{tout} : Maybe<&2, T.Out>},
  +hi_seen: {T.Reg.seen(i, cn) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Push.with(Ob.Ctx{m, Ob.Spills.of(peak0)}, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(d), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.global_get{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (+hgl_len, (+hg, +cs))))))))))))))))) = hsr
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hi8 = u32.lt8_of_reg_seen(i, cn, hi_seen, hg_cn)
  +hi_lt_gl: {Nat.is_lt(U32.to_nat(i), List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws))) == True{} : Bool} =
    nat.lt_le_lt(U32.to_nat(i), 8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws)),
      nat.lt_le_lt(U32.to_nat(i), cn.g(cn), 8n, reg_seen.to_lt(i, cn, hi_seen), hg_cn), hgl_len)
  +bs_x = Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n))))
  +hc_x = code_span.pure.fst(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n))), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o), Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n))), Xe.Code.bytes(rest, ctx, U32.inc(d), n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hok = push_depth.slot_ok(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_len = push_depth.d2_len(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  +hd2_le = push_depth.d2_le(m, peak0, d, p, ps, rest, stk, hnc, hlt, hd_len, hd_le, hp_le, hpk_lt)
  wasm_at.of_lt(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.global_get{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout),
    Ex.Wasm.Store.globals(ws), i, True{}, hi_lt_gl, hgl_t,
    +v => +eat => hv =>
      +q = In.step.instr.reg(e, rs, xb, bits, ctx, d, rsp, rbp, i, Ex.Wasm.Store.globals(ws), H.W64(0, p0), H.W64(0, p1), nf, argc, v, stk,
        hi8, bss.ge64(Mc.Env.bss(e), hbss), hd_len, hfs, hok, hg, eat, hp_reg, hstk, cs, hc_x)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_get{i}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{v, stk}, locs}, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(ws), i), Some{v}, eat) :
          {Ex.Wasm.step.plain(Ex.Wasm.push(_, stk, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{v, stk}, locs}, ws} : Ex.Wasm.Step}; {==})
      Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.global_get{i}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, Con{v, stk}, locs, mask, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), Con{True{}, vs}, tw, tout,
        hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (hv, hst), hd2_len, hd2_le, hp_le, htyp, hseen, hdef, hca, q)})

def step.plain.reg_set(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +i: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +w: Word(64n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hg_cn: {Nat.is_le(cn.g(cn), 8n) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hi_seen: {T.Reg.seen(i, cn) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.reg(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), i, o),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.global_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +a = U32.sub(d, 1)
  +v: Sx.Wasm.Value = Sx.Wasm.Value.i64{w}
  +hi8 = u32.lt8_of_reg_seen(i, cn, hi_seen, hg_cn)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +ha_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
  +ha_le_p: {U32.is_le(a, p) == True{} : Bool} =
    Op.u32.le.trans(a, d, p, Wd.u32.lt.to_le(a, d, u32.sub1.lt(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)), hd_le)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{a, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{a, p, ps}), hp_le)
  +ha_le_pk: {U32.is_le(a, peak0) == True{} : Bool} = Op.u32.le.trans(a, p, peak0, ha_le_p, hp_le_pk)
  +hsf_a = Wd.spills_fit.of_le(m, peak0, a, hnc, hlt, ha_le_pk)
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{v, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hstk_r = stack_rel.tail(rs, xb, rbp, ctx, v, r1, hstk1)
  +ev_slot = slot_val.top_sub1(rs, xb, rbp, ctx, d, v, r1, hd_len1, hstk1)
  +bs_x = Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i))
  +hc_x = code_span.pure.fst(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i), Xe.Code.bytes(rest, ctx, a, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i), Xe.Code.bytes(rest, ctx, a, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = In.step.instr.reg_set(e, rs, xb, bits, ctx, a, i, rsp, rbp, v, r1,
    hi8, bss.ge64(Mc.Env.bss(e), hbss), ev_slot, hfs, hp_reg, Wd.store_rel.code_same(e, xb, ws, nf, argc, tab, hsr), hc_x)
  +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_set{i}, w_rest}, labels, 1n, stk, locs}, ws) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r1, locs}, Ex.Wasm.Store.with_globals(ws, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(ws), i, v))} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{v, r1}, estk) :
      {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_set{i}, w_rest}, labels, 1n, _, locs}, ws) ==
       Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r1, locs}, Ex.Wasm.Store.with_globals(ws, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(ws), i, v))} : Ex.Wasm.Step}; {==})
  Inl{lift.store_reg(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.global_set{i}, bs_x, rest, tail_bs, w_rest, labels, 1n, i, v, stk, r1, locs, mask, a, p, ps, us, tw, tout,
    hi8, hfs, hsf_a, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, Unit{}, hstk_r, hc_rest, hw, hst_r, ha_len, ha_le_p, hp_le, htyp, hseen, hdef, hca, q)}

# 4C. Memory loads: load{off}, load8{}, flat_load{}
def step.plain.load.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +off: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {In.env.p0(e) == H.W64(0, p0) : Word(64n)},
  +hp0: XMm.PagesOk(In.env.p0(e)), +hmb: St.MemBytes(xb, 512, wb0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
      +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk)
      +hok = slot_ok.of_sub1(m, peak0, d, List.length(&2, Sx.Wasm.Value, r1), hnc, hlt, hd_le_pk, hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool}; efits)
      +bs_x = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load(off, ctx, a))
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load(off, ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load(off, ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.load.ok(e, rs, xb, bits, ctx, a, off, rsp, rbp, idx, r1, wb0, ho, hp0, hcode, hfits_e, hmb, ea_len, hfs, hok, hp_reg, hstk1, cs, hc_x)
      +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Value.i32{idx}, H.W64(0, off), r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load(8n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, off)), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load.if(_, 8n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, off))), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step}; {==})
      Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, Con{res_v, r1}, locs, mask, d, p, ps, Con{True{}, us}, tw, tout,
        hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (Unit{}, hst_r), hd_len1, hd_le, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load(off, ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.load.trap(e, rs, xb, bits, ctx, a, off, rsp, rbp, idx, r1, ho, hp0, hcode, hfits_e, ea_len, hfs, hp_reg, hstk1, cs, hc_x)
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Value.i32{idx}, H.W64(0, off), r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load(8n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, off)), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load.if(_, 8n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, off))), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.load(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +off: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (_, (_, (+h0l, (_, (_, (+mb0, (_, (_, (_, (_, (_, +cs))))))))))))))))) = hsr
  +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
  +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
  step.plain.load.go(WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, off, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, p0, p1, wb0, wb1, em, ep0, hp0, mb0, cs, {==},
    estk, hst_r, ho, hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

def step.plain.load8.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {In.env.p0(e) == H.W64(0, p0) : Word(64n)},
  +hp0: XMm.PagesOk(In.env.p0(e)), +hmb: St.MemBytes(xb, 512, wb0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
      +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk)
      +hok = slot_ok.of_sub1(m, peak0, d, List.length(&2, Sx.Wasm.Value, r1), hnc, hlt, hd_le_pk, hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool}; efits)
      +bs_x = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a))
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.load8.ok(e, rs, xb, bits, ctx, a, rsp, rbp, idx, r1, wb0, hp0, hcode, hfits_e, hmb, ea_len, hfs, hok, hp_reg, hstk1, cs, hc_x)
      +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, WmM.Wasm.Bytes.read(1n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, 0))))}
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(8n, WmM.Wasm.Mem.load(1n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, w)}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(8n, WmM.Wasm.Mem.load.if(_, 1n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, 0))), w => Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, w)}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step}; {==})
      Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, Con{res_v, r1}, locs, mask, d, p, ps, Con{True{}, us}, tw, tout,
        hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (Unit{}, hst_r), hd_len1, hd_le, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.load8.trap(e, rs, xb, bits, ctx, a, rsp, rbp, idx, r1, hp0, hcode, hfits_e, ea_len, hfs, hp_reg, hstk1, cs, hc_x)
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(8n, WmM.Wasm.Mem.load(1n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, w)}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(8n, WmM.Wasm.Mem.load.if(_, 1n, False{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, 0))), w => Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, w)}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.load8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (_, (_, (+h0l, (_, (_, (+mb0, (_, (_, (_, (_, (_, +cs))))))))))))))))) = hsr
  +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
  +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
  step.plain.load8.go(WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, p0, p1, wb0, wb1, em, ep0, hp0, mb0, cs, {==},
    estk, hst_r, hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

def step.plain.flat_load.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep1: {In.env.p1(e) == H.W64(0, p1) : Word(64n)},
  +hp0: XMm.PagesOk(In.env.p0(e)), +hp1: XMm.PagesOk(In.env.p1(e)), +hmb1: St.MemBytes(xb, 514, wb1), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
      +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk)
      +hok = slot_ok.of_sub1(m, peak0, d, List.length(&2, Sx.Wasm.Value, r1), hnc, hlt, hd_le_pk, hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool}; efits)
      +bs_x = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a))
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.flat_load.ok(e, rs, xb, bits, ctx, a, rsp, rbp, idx, r1, wb1, hp0, hp1, hcode, hfits_e, hmb1, ea_len, hfs, hok, hp_reg, hstk1, cs, hc_x)
      +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wb1, Word.add(64n, H.W64(0, idx), H.W64(0, 0)))}
      +em1 = wasm.store_mem1.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 1), Some{WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}}, em1) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 1, Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load(8n, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load.if(_, 8n, False{}, wb1, Word.add(64n, H.W64(0, idx), H.W64(0, 0))), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, Con{res_v, r1}, locs}, ws} : Ex.Wasm.Step}; {==})
      Inl{lift.step_op_ok(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, Con{res_v, r1}, locs, mask, d, p, ps, Con{True{}, us}, tw, tout,
        hfs, hm, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw, (Unit{}, hst_r), hd_len1, hd_le, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r1) : Nat} = u32.sub1.to_nat(d, List.length(&2, Sx.Wasm.Value, r1), hd_len1)
      +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a),
        Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.flat_load.trap(e, rs, xb, bits, ctx, a, rsp, rbp, idx, r1, hp0, hp1, hcode, hfits_e, ea_len, hfs, hp_reg, hstk1, cs, hc_x)
      +em1 = wasm.store_mem1.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{idx}, r1}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 1), Some{WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}}, em1) :
          {Ex.Wasm.step.plain(Ex.Wasm.load.mem(_, 1, Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load(8n, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, WmM.Wasm.Mem.load.if(_, 8n, False{}, wb1, Word.add(64n, H.W64(0, idx), H.W64(0, 0))), w => Sx.Wasm.Value.i64{w}, r1, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.flat_load(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{U32{wx}}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (_, (+h0l, (_, (+h1l, (_, (+mb1, (_, (_, (_, (_, +cs))))))))))))))))) = hsr
  +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
  +ep1 = Equal.trans(Word(64n), In.env.p1(e), Ct.Env.p1(e), H.W64(0, p1), in_env.p1_eq(e), ep1_c)
  +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
  +hp1: XMm.PagesOk(In.env.p1(e)) = (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) : XMm.PagesOk(_); pages_ok.of_le(p1, h1l))
  step.plain.flat_load.go(WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, p0, p1, wb0, wb1, em, ep1, hp0, hp1, mb1, cs, {==},
    estk, hst_r, hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

# 4D. Memory stores: store{off}, store8{}, flat_store{}
def step.plain.store.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +off: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0_c: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1_c: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(ws) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(ws) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(ws), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +ha_le_p: {U32.is_le(a, p) == True{} : Bool} = Op.u32.le.trans(a, d, p, u32.sub2.le(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2), hd_le)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{a, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{a, p, ps}), hp_le)
      +hsf2 = Wd.spills_fit.of_le(m, peak0, a, hnc, hlt, Op.u32.le.trans(a, p, peak0, ha_le_p, hp_le_pk))
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool}; efits)
      +nc_pair = Iv.fits.no_carry8(In.env.p0(e), idx, off, hp0, ho, hfits_e)
      +hnc_io = Op.p2.fst({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
      +hnc7 = Op.p2.snd({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
      +lo = U32.add(idx, off)
      +bs_x = Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store(off, ctx, a, b))
      +hc_x = code_span.pure.fst(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store(off, ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store(off, ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.store.ok(e, rs, xb, bits, ctx, a, b, off, rsp, rbp, idx, w, r2, ho, hp0, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +xb2 = St.Bytes.store64(xb, H.W64(512, lo), w)
      +m0_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wb0, w)}
      +ws2 = Ex.Wasm.Store.with_mem(ws, 0, m0_2)
      +hsr2 = Wd.store_rel.heap64(e, xb, ws, nf, argc, tab, p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, lo, w, hnc7)
      +hcm0 = Wd.call_mem.heap64(xb, xb, Word.zero(64n), False{}, lo, w, Wd.call_mem.refl(xb, Word.zero(64n)), hnc7)
      +hcm1 = Wd.call_mem.heap64(xb, xb, Iv.SlotAddr(rbp, 1), False{}, lo, w, Wd.call_mem.refl(xb, Iv.SlotAddr(rbp, 1)), hnc7)
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 0, None{}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, off), r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(8n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, off), w), 0, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 8n, False{}, H.W64(0, p0), None{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, off)), w), 0, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, off)), H.W64(0, lo), In.add_w64_0.nc(idx, off, hnc_io)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, Ex.Wasm.Store.with_mem(ws, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(8n, False{}, _, wb0, w)})} ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step}; {==})
      Inl{lift.mem_store(e, rs, xb, xb2, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, ws2,
        Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, r2, locs, mask, a, p, ps, us, tw, tout,
        hfs, hsf2, hm, hcm0, hcm1, hsr2, Wd.store_with_mem.globals(ws, 0, m0_2), hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw,
        hst_r, ea_len, ha_le_p, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store(off, ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.store.trap(e, rs, xb, bits, ctx, a, b, off, rsp, rbp, idx, w, r2, ho, hp0, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 0, None{}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, off), r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(8n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, off), w), 0, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 8n, False{}, H.W64(0, p0), None{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, off)), w), 0, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.store(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +off: U32, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl, (+hg, +cs))))))))))))))))) = hsr
  step.plain.store.go(WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, off, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout,
    p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, {==},
    estk, hst_r, ho, hcode, hfs, hnc, hlt, hm, hp_reg, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

def step.plain.store8.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0_c: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1_c: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(ws) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(ws) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(ws), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store8_r11_bl(Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +ha_le_p: {U32.is_le(a, p) == True{} : Bool} = Op.u32.le.trans(a, d, p, u32.sub2.le(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2), hd_le)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{a, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{a, p, ps}), hp_le)
      +hsf2 = Wd.spills_fit.of_le(m, peak0, a, hnc, hlt, Op.u32.le.trans(a, p, peak0, ha_le_p, hp_le_pk))
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool}; efits)
      +bs_x = Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b))
      +hc_x = code_span.pure.fst(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.store8.ok(e, rs, xb, bits, ctx, a, b, rsp, rbp, idx, w, r2, hp0, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +b8 = Sd.Word.low(8n, 56n, w)
      +xb2 = XM.Bytes.set(xb, H.W64(512, idx), b8)
      +m0_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, idx), wb0, b8)}
      +ws2 = Ex.Wasm.Store.with_mem(ws, 0, m0_2)
      +hsr2 = Wd.store_rel.heap8(e, xb, ws, nf, argc, tab, p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, idx, b8)
      +hcm0 = Wd.call_mem.heap8(xb, xb, Word.zero(64n), idx, b8, Wd.call_mem.refl(xb, Word.zero(64n)))
      +hcm1 = Wd.call_mem.heap8(xb, xb, Iv.SlotAddr(rbp, 1), idx, b8, Wd.call_mem.refl(xb, Iv.SlotAddr(rbp, 1)))
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 0, Some{8n}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(1n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, 0), b8), 0, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 1n, False{}, H.W64(0, p0), None{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, 0)), b8), 0, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), X.adc.zero(64n, H.W64(0, idx))) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, Ex.Wasm.Store.with_mem(ws, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(1n, False{}, _, wb0, b8)})} ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step}; {==})
      Inl{lift.mem_store(e, rs, xb, xb2, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, ws2,
        Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, r2, locs, mask, a, p, ps, us, tw, tout,
        hfs, hsf2, hm, hcm0, hcm1, hsr2, Wd.store_with_mem.globals(ws, 0, m0_2), hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw,
        hst_r, ea_len, ha_le_p, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.store8.trap(e, rs, xb, bits, ctx, a, b, rsp, rbp, idx, w, r2, hp0, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +b8 = Sd.Word.low(8n, 56n, w)
      +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 0, Some{8n}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(1n, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, _, H.W64(0, 0), b8), 0, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 1n, False{}, H.W64(0, p0), None{}, wb0, Word.add(64n, H.W64(0, idx), H.W64(0, 0)), b8), 0, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.store8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store8_r11_bl(Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl, (+hg, +cs))))))))))))))))) = hsr
  step.plain.store8.go(WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout,
    p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, {==},
    estk, hst_r, hcode, hfs, hnc, hlt, hm, hp_reg, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

def step.plain.flat_store.go(fits: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(ws) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0_c: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1_c: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(ws) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(ws) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(ws))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(ws), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +efits: {WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == fits : Bool},
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match fits:
    case True{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +ep1 = Equal.trans(Word(64n), In.env.p1(e), Ct.Env.p1(e), H.W64(0, p1), in_env.p1_eq(e), ep1_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hp1: XMm.PagesOk(In.env.p1(e)) = (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) : XMm.PagesOk(_); pages_ok.of_le(p1, h1l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +ha_le_p: {U32.is_le(a, p) == True{} : Bool} = Op.u32.le.trans(a, d, p, u32.sub2.le(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2), hd_le)
      +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{a, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{a, p, ps}), hp_le)
      +hsf2 = Wd.spills_fit.of_le(m, peak0, a, hnc, hlt, Op.u32.le.trans(a, p, peak0, ha_le_p, hp_le_pk))
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool}; efits)
      +nc_pair = Iv.fits.no_carry8(In.env.p1(e), idx, 0, hp1, {==}, hfits_e)
      +hnc7_raw = Op.p2.snd({H.carry(idx, 0) == False{} : Bool}, {H.carry(U32.add(idx, 0), 7) == False{} : Bool}, nc_pair)
      +hnc7: {H.carry(idx, 7) == False{} : Bool} = (%In.u32.add.zero_r(idx) : {H.carry(_, 7) == False{} : Bool}; hnc7_raw)
      +bs_x = Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b))
      +hc_x = code_span.pure.fst(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_rest = code_span.pure.snd(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +q = In.step.instr.flat_store.ok(e, rs, xb, bits, ctx, a, b, rsp, rbp, idx, w, r2, hp0, hp1, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +xb2 = St.Bytes.store64(xb, H.W64(514, idx), w)
      +m1_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, idx), wb1, w)}
      +ws2 = Ex.Wasm.Store.with_mem(ws, 1, m1_2)
      +hsr2 = Wd.store_rel.flat64(e, xb, ws, nf, argc, tab, p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, idx, w, hnc7)
      +hcm0 = Wd.call_mem.heap64(xb, xb, Word.zero(64n), True{}, idx, w, Wd.call_mem.refl(xb, Word.zero(64n)), hnc7)
      +hcm1 = Wd.call_mem.heap64(xb, xb, Iv.SlotAddr(rbp, 1), True{}, idx, w, Wd.call_mem.refl(xb, Iv.SlotAddr(rbp, 1)), hnc7)
      +em1 = wasm.store_mem1.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, _, locs}, ws) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 1), Some{WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}}, em1) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 1, None{}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(8n, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, _, H.W64(0, 0), w), 1, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), True{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 8n, False{}, H.W64(0, p1), None{}, wb1, Word.add(64n, H.W64(0, idx), H.W64(0, 0)), w), 1, r2, ws), w_rest, labels, 1n, locs) ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), X.adc.zero(64n, H.W64(0, idx))) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, Ex.Wasm.Store.with_mem(ws, 1, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, WmM.Wasm.Bytes.write(8n, False{}, _, wb1, w)})} ==
           Ex.Wasm.Step.next{Ex.Wasm.Frame{w_rest, labels, 1n, r2, locs}, ws2} : Ex.Wasm.Step}; {==})
      Inl{lift.mem_store(e, rs, xb, xb2, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, ws2,
        Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, bs_x, rest, tail_bs, w_rest, labels, 1n,
        stk, r2, locs, mask, a, p, ps, us, tw, tout,
        hfs, hsf2, hm, hcm0, hcm1, hsr2, Wd.store_with_mem.globals(ws, 1, m1_2), hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hc_rest, hw,
        hst_r, ea_len, ha_le_p, hp_le, htyp, hseen, hdef, hca, q)}
    case False{}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +idx: U32 = U32{wx}
      +ep0 = Equal.trans(Word(64n), In.env.p0(e), Ct.Env.p0(e), H.W64(0, p0), in_env.p0_eq(e), ep0_c)
      +ep1 = Equal.trans(Word(64n), In.env.p1(e), Ct.Env.p1(e), H.W64(0, p1), in_env.p1_eq(e), ep1_c)
      +hp0: XMm.PagesOk(In.env.p0(e)) = (%Equal.sym(Word(64n), In.env.p0(e), H.W64(0, p0), ep0) : XMm.PagesOk(_); pages_ok.of_le(p0, h0l))
      +hp1: XMm.PagesOk(In.env.p1(e)) = (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) : XMm.PagesOk(_); pages_ok.of_le(p1, h1l))
      +hd_len2: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, r2) : Nat} =
        (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
      +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub2.to_nat(d, List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, r2) : Nat} = u32.sub1.to_nat(d, 1n+List.length(&2, Sx.Wasm.Value, r2), hd_len2)
      +hstk2: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
      +hfits_e: {WmM.Wasm.Mem.fits(In.env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool} =
        (%Equal.sym(Word(64n), In.env.p1(e), H.W64(0, p1), ep1) :
          {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool}; efits)
      +hc_x = code_span.pure.fst(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b),
        Xe.Code.bytes(rest, ctx, a, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +tr = In.step.instr.flat_store.trap(e, rs, xb, bits, ctx, a, b, rsp, rbp, idx, w, r2, hp0, hp1, hcode, hfits_e, ea_len, eb_len, hfs, hp_reg, hstk2, cs, hc_x)
      +em1 = wasm.store_mem1.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
      +hw: {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, stk, locs}, ws) ==
            Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, r2}}, estk) :
          {Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, w_rest}, labels, 1n, _, locs}, ws) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 1), Some{WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}}, em1) :
          {Ex.Wasm.step.plain(Ex.Wasm.store.mem(_, 1, None{}, Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i32{idx}, H.W64(0, 0), r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, wx), H.W64(0, idx), H.extend_u(idx)) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store(8n, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, _, H.W64(0, 0), w), 1, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), False{}, efits) :
          {Ex.Wasm.step.plain(Ex.Wasm.stored(WmM.Wasm.Mem.store.if(_, 8n, False{}, H.W64(0, p1), None{}, wb1, Word.add(64n, H.W64(0, idx), H.W64(0, 0)), w), 1, r2, ws), w_rest, labels, 1n, locs) == Ex.Wasm.Step.trap{ws} : Ex.Wasm.Step}; {==})
      Inr{Inl{(tr, (ws, hw))}}

def step.plain.flat_store(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +wx: Word(32n), +w: Word(64n), +r2: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{U32{wx}}, r2}} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r2, us),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 2), p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 3, Ob.X.mov32(11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), 11, o)))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 2), n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl, (+hg, +cs))))))))))))))))) = hsr
  step.plain.flat_store.go(WmM.Wasm.Mem.fits(H.W64(0, p1), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, U32{wx})), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)),
    e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
    d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout,
    p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs, {==},
    estk, hst_r, hcode, hfs, hnc, hlt, hm, hp_reg, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc)

# 4E. Memory grow: grow{} and flat_grow{}
def step.plain.grow(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +dg: U32, +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{dg}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +epages: {Ex.Wasm.Fixed.pages(fx) == Ct.Env.pages(e) : Word(64n)},
  +hc_stub: Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.Grow.va()),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), Ob.R.rbx(),
      Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), Ob.R.rbx(), o))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl, (+hg, +cs))))))))))))))))) = hsr
  (_, (_, (_, (_, (_, (_, (_, (_, (+hp0_mem, (_, (_, (_, (+hptr0, _))))))))))))) = hg
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +a = U32.sub(d, 1)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
  +hsf_d = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk))
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{dg}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.grow(ctx, a),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.grow(ctx, a),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Ct.step.instr.grow(e, rs, xb, bits, rsp, rbp, ctx, d, p0, dg, r1, h0g, hbss, hp0_mem, hptr0, hd_len1, hfs, hsf_d, hp_reg, hstk1, cs, hc_stub, hc_x)
  +em0 = wasm.store_mem0.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
  +rhs_p: Ex.Wasm.Plain =
    Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p0, dg)}, r1},
      Ex.Wasm.Store.with_mem(
        Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p0, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws),
        0, WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, Ct.Grow.granted(e, p0, dg), U32.add(p0, dg), p0)), None{}, wb0})}
  +hw_p: {Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Sx.Wasm.Value.i32{dg}, r1}, ws) == rhs_p : Ex.Wasm.Plain} =
    (%Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 0), Some{WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}}, em0) :
      {Ex.Wasm.exec.memory_grow.by(_, Sx.Wasm.Value.i32{dg}, 0, Ex.Wasm.Fixed.pages(fx), r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(U32, Ex.Wasm.u32(H.W64(0, p0)), p0, wasm.u32.of_w64(p0)) :
      {Ex.Wasm.grow32(0, _, Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}), None{}, wb0, dg, r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(Word(64n), Ex.Wasm.Fixed.pages(fx), Ct.Env.pages(e), epages) :
      {Ex.Wasm.grow32(0, p0, Ex.Wasm.limit32(_, None{}), None{}, wb0, dg, r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(Bool & Ex.Wasm.Store, Ex.Wasm.Store.grow(Ct.Grow.in_lim(e, p0, dg), ws),
       (Ct.Grow.granted(e, p0, dg), Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p0, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws)),
       wasm.store_grow.eq(Ct.Grow.in_lim(e, p0, dg), e, ws, eg)) :
      {Ex.Wasm.grow32.done(_, 0, p0, U32.add(p0, dg), None{}, wb0, r1) == rhs_p : Ex.Wasm.Plain};
     wasm.grow32_done.eq(Ct.Grow.granted(e, p0, dg), False{}, e, ws, p0, dg, wb0, r1, {==}))
  +hw = Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, pl => Ex.Wasm.step.plain(pl, w_rest, labels, 1n, locs),
    Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, Con{Sx.Wasm.Value.i32{dg}, r1}, ws),
    Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p0, dg)}, r1},
      Ex.Wasm.Store.with_mem(
        Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p0, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws),
        0, WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, Ct.Grow.granted(e, p0, dg), U32.add(p0, dg), p0)), None{}, wb0})}, hw_p)
  +res: StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, Con{Sx.Wasm.Value.i32{dg}, r1}, locs, mask, tw, tout) =
    lift.grow(False{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, d, p, ps, dg, r1, locs, mask, us, tw, tout,
      p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs,
      hfs, hm, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r, hd_len1, hd_le, hp_le, htyp, hseen, hdef, hca, hc_rest, hw, q)
  Inl{(%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{dg}, r1}, estk) :
    StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)}

def step.plain.flat_grow(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +dg: U32, +r1: List<&2, Sx.Wasm.Value>,
  +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask, +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +estk: {stk == Con{Sx.Wasm.Value.i32{dg}, r1} : List<&2, Sx.Wasm.Value>},
  +hst_r: Wd.StackTyped(r1, us),
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +epages: {Ex.Wasm.Fixed.pages(fx) == Ct.Env.pages(e) : Word(64n)},
  +hc_stub: Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.FlatGrow.va()),
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{False{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Store.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), Ob.R.rbx(),
      Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), Ob.R.rbx(), o))),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0_c, (+ep1_c, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl, (+hg, +cs))))))))))))))))) = hsr
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (+hp1_mem, (_, (_, (_, +hptr1))))))))))))) = hg
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +a = U32.sub(d, 1)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, r1) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +hp_le_pk: {U32.is_le(p, peak0) == True{} : Bool} =
    Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{d, p, ps}), hp_le)
  +hsf_d = Wd.spills_fit.of_le(m, peak0, d, hnc, hlt, Op.u32.le.trans(d, p, peak0, hd_le, hp_le_pk))
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{dg}, r1}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hc_x = code_span.pure.fst(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.flat_grow(ctx, a),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_rest = code_span.pure.snd(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.flat_grow(ctx, a),
    Xe.Code.bytes(rest, ctx, d, n, tail_bs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +q = Ct.step.instr.flat_grow(e, rs, xb, bits, rsp, rbp, ctx, d, p1, dg, r1, h1g, hbss, hp1_mem, hptr1, hd_len1, hfs, hsf_d, hp_reg, hstk1, cs, hc_stub, hc_x)
  +em1 = wasm.store_mem1.eq(ws, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}, em)
  +rhs_p: Ex.Wasm.Plain =
    Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p1, dg)}, r1},
      Ex.Wasm.Store.with_mem(
        Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p1, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws),
        1, WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, Ct.Grow.granted(e, p1, dg), U32.add(p1, dg), p1)), None{}, wb1})}
  +hw_p: {Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Sx.Wasm.Value.i32{dg}, r1}, ws) == rhs_p : Ex.Wasm.Plain} =
    (%Equal.sym(Maybe<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mem(ws, 1), Some{WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}}, em1) :
      {Ex.Wasm.exec.memory_grow.by(_, Sx.Wasm.Value.i32{dg}, 1, Ex.Wasm.Fixed.pages(fx), r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(U32, Ex.Wasm.u32(H.W64(0, p1)), p1, wasm.u32.of_w64(p1)) :
      {Ex.Wasm.grow32(1, _, Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{}), None{}, wb1, dg, r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(Word(64n), Ex.Wasm.Fixed.pages(fx), Ct.Env.pages(e), epages) :
      {Ex.Wasm.grow32(1, p1, Ex.Wasm.limit32(_, None{}), None{}, wb1, dg, r1, ws) == rhs_p : Ex.Wasm.Plain};
     %Equal.sym(Bool & Ex.Wasm.Store, Ex.Wasm.Store.grow(Ct.Grow.in_lim(e, p1, dg), ws),
       (Ct.Grow.granted(e, p1, dg), Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p1, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws)),
       wasm.store_grow.eq(Ct.Grow.in_lim(e, p1, dg), e, ws, eg)) :
      {Ex.Wasm.grow32.done(_, 1, p1, U32.add(p1, dg), None{}, wb1, r1) == rhs_p : Ex.Wasm.Plain};
     wasm.grow32_done.eq(Ct.Grow.granted(e, p1, dg), True{}, e, ws, p1, dg, wb1, r1, {==}))
  +hw = Equal.cong(Ex.Wasm.Plain, Ex.Wasm.Step, pl => Ex.Wasm.step.plain(pl, w_rest, labels, 1n, locs),
    Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 1, Con{Sx.Wasm.Value.i32{dg}, r1}, ws),
    Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{Ct.Grow.res_u32(e, p1, dg)}, r1},
      Ex.Wasm.Store.with_mem(
        Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p1, dg), Ex.Wasm.Store.with_grows(ws, List.drop(&2, Bool, Ex.Wasm.Store.grows(ws), 1n)), ws),
        1, WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, Ct.Grow.granted(e, p1, dg), U32.add(p1, dg), p1)), None{}, wb1})}, hw_p)
  +res: StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, Con{Sx.Wasm.Value.i32{dg}, r1}, locs, mask, tw, tout) =
    lift.grow(True{}, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, d, p, ps, dg, r1, locs, mask, us, tw, tout,
      p0, p1, wb0, wb1, em, ep0_c, ep1_c, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl, hg, cs,
      hfs, hm, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r, hd_len1, hd_le, hp_le, htyp, hseen, hdef, hca, hc_rest, hw, q)
  Inl{(%Equal.sym(List<&2, Sx.Wasm.Value>, stk, Con{Sx.Wasm.Value.i32{dg}, r1}, estk) :
    StepNext(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
      Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, _, locs, mask, tw, tout); res)}

# 4F. PlainInstr predicate, PlainWasm head, and step.one_plain dispatcher
def PlainInstr(x: Em.Instr) -> Bool:
  match x:
    case Em.Instr.call{_, _}: False{}
    case Em.Instr.jump{_, _}: False{}
    case Em.Instr.goto{_}: False{}
    case Em.Instr.if{_, _}: False{}
    case Em.Instr.when{_}: False{}
    case _: True{}

def PlainWasm(x: Em.Instr, +n: Nu.Nums) -> Sx.Wasm.Instr:
  match x:
    case Em.Instr.op{o}: C.Op.instr(Lo.Low.op(o))
    case Em.Instr.i64{hi, lo}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}
    case Em.Instr.mask{mk}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(mk))}}
    case Em.Instr.ctor{k, flags, lo}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(Em.Hi(Nu.Lab(n, k), flags), lo)}}
    case Em.Instr.kind{k}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, Nu.Lab(n, k))}}
    case Em.Instr.lab{k}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Fx.Cut(Nu.Lab(n, k)))}}
    case Em.Instr.ref{hi, s0, k, u}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, Fx.Cut(Nu.Fun(n, s0, k, u)))}}
    case Em.Instr.i32{x0}: Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x0}}
    case Em.Instr.get{i}: Sx.Wasm.Instr.local_get{i}
    case Em.Instr.set{i}: Sx.Wasm.Instr.local_set{i}
    case Em.Instr.tee{i}: Sx.Wasm.Instr.local_tee{i}
    case Em.Instr.reg{i}: Sx.Wasm.Instr.global_get{i}
    case Em.Instr.reg_set{i}: Sx.Wasm.Instr.global_set{i}
    case Em.Instr.load{off}: Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}
    case Em.Instr.store{off}: Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}
    case Em.Instr.load8{}: Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}
    case Em.Instr.store8{}: Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}
    case Em.Instr.grow{}: Sx.Wasm.Instr.memory_grow{0}
    case Em.Instr.flat_load{}: Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}
    case Em.Instr.flat_store{}: Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}
    case Em.Instr.flat_grow{}: Sx.Wasm.Instr.memory_grow{1}
    case Em.Instr.call{u, _}: Sx.Wasm.Instr.call{u}
    case Em.Instr.jump{f, _}: Sx.Wasm.Instr.return_call{Wd.Jump.idx(f, n)}
    case Em.Instr.goto{t}: Sx.Wasm.Instr.return_call_indirect{0, t}
    case Em.Instr.if{a, b}: Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(Lo.Low.code(a, n), Nil{}), C.As.code(Lo.Low.code(b, n), Nil{})}
    case Em.Instr.when{a}: Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(Lo.Low.code(a, n), Nil{}), Nil{}}

def step.one_plain(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +n: Nu.Nums, +cn: V.Cn, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +fx: Ex.Wasm.Fixed, +ws: Ex.Wasm.Store,
  x: Em.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  hplain: {PlainInstr(x) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hg_cn: {Nat.is_le(cn.g(cn), 8n) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +epages: {Ex.Wasm.Fixed.pages(fx) == Ct.Env.pages(e) : Word(64n)},
  +hc_grow0: Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.Grow.va()),
  +hc_grow1: Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.FlatGrow.va()),
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp), +hsr: Wd.StoreRel(e, xb, ws, nf, argc, tab),
  +hgl_t: AllTyped(Ex.Wasm.Store.globals(ws), True{}),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0), +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: AllTyped(locs, tw), +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{x, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{x, rest}, n), cn, tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{x, rest}, n), cn, U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{x, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{x, rest}, n, cn) == True{} : Bool},
  hc: Mc.CodeSpan(Xe.Code.bytes(Con{x, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, n, tail_bs),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
    PlainWasm(x, n), rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout):
  match x hplain hp_le htyp hseen hdef hca hc:
    case Em.Instr.op{+op} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      lift.plain_to_step(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        C.Op.instr(Lo.Low.op(op)), rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout,
        hgl_t, hfl, hloc_t, hloc_len, hmn_le,
        step.one_op(op, e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
          rest, tail_bs, w_rest, labels, d, p, ps, stk, locs, mask, vs, tw, tout,
          hfs, hr8, hnc, hlt, hm, hp_reg, hsr, hlm, hfl, hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0))
    case Em.Instr.i64{+hi, +lo} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.i64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, hi, lo, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0)
    case Em.Instr.mask{+mk} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.mask(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, mk, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0)
    case Em.Instr.i32{+x0} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.i32(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, x0, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0)
    case Em.Instr.ctor{+k, +flags, +lo} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.push_imm64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Em.Hi(Nu.Lab(n, k), flags), lo, lo, {==}, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0)
    case Em.Instr.kind{+k} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.kind(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Nu.Lab(n, k), rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0)
    case Em.Instr.lab{+k} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.push_imm64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Em.Hi(Em.Kind.lab(), Em.Flag.data()), Nu.Lab(n, k), Fx.Cut(Nu.Lab(n, k)),
        Fx.cut.eq(Nu.Lab(n, k), bool.and_fst(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(rest, n, cn), hca0)),
        rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, bool.and_snd(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(rest, n, cn), hca0), hc0)
    case Em.Instr.ref{+hi, +s0, +k, +u} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.push_imm64(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        hi, Nu.Fun(n, s0, k, u), Fx.Cut(Nu.Fun(n, s0, k, u)),
        Fx.cut.eq(Nu.Fun(n, s0, k, u), bool.and_fst(Fx.is_cut(Nu.Fun(n, s0, k, u)), Wd.CallArityOk(rest, n, cn), hca0)),
        rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, bool.and_snd(Fx.is_cut(Nu.Fun(n, s0, k, u)), Wd.CallArityOk(rest, n, cn), hca0), hc0)
    case Em.Instr.get{+i} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.get(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, i, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0,
        bool.and_fst(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
        bool.and_snd(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
        bool.and_fst(Wd.InitMask.has(mask, i), Wd.DefInit(rest, mask), hd0),
        bool.and_snd(Wd.InitMask.has(mask, i), Wd.DefInit(rest, mask), hd0), hca0, hc0)
    case Em.Instr.set{+i} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{+b, +us} hst0 +ht1:
          +eb: {b == tw : Bool} = v_same.eq(b, tw, T.when.ok(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, us), tout, ht1))
          +ht2 = T.when.r(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, us), tout, ht1)
          pop1_any(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.local_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout),
            stk, tw, us, (%eb : Wd.StackTyped(stk, Con{_, us}); hst0),
            v => r1 => estk => hv => hst_r =>
              step.plain.set(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, i, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, v, r1, locs, mask, us, tw, tout, estk, hv, hst_r, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht2,
                bool.and_fst(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                bool.and_snd(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.local_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.tee{+i} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{+b, +us} hst0 +ht1:
          +eb: {b == tw : Bool} = v_same.eq(b, tw, T.when.ok(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, us}), tout, ht1))
          +ht2 = T.when.r(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, us}), tout, ht1)
          pop1_any(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.local_tee{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout),
            stk, tw, us, (%eb : Wd.StackTyped(stk, Con{_, us}); hst0),
            v => r1 => estk => hv => hst_r =>
              step.plain.tee(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, i, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, v, r1, locs, mask, us, tw, tout, estk, hv, hst_r, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht2,
                bool.and_fst(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                bool.and_snd(Nat.is_lt(U32.to_nat(i), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.local_tee{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.reg{+i} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      step.plain.reg(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, i, rest, tail_bs, w_rest, labels,
        d, p, ps, stk, locs, mask, vs, tw, tout, hfs, hnc, hlt, hm, hpk_lt, hg_cn, hbss, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le, hp0, ht0,
        bool.and_fst(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
        bool.and_snd(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
        hd0, hca0, hc0)
    case Em.Instr.reg_set{+i} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{True{}, +us} hst0 +ht1:
          pop1_i64(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.global_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            w => r1 => estk => hst_r =>
              step.plain.reg_set(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, i, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, w, r1, locs, mask, us, tw, tout, estk, hst_r, hfs, hnc, hlt, hm, hg_cn, hbss, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1,
                bool.and_fst(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                bool.and_snd(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)), hs0),
                hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.global_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{False{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.global_set{i}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.load{+off} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{False{}, +us} hst0 +ht1:
          pop1_i32(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => r1 => estk => hst_r =>
              step.plain.load(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, off, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, estk, hst_r,
                bool.and_fst(U32.is_lt(off, 2147483648), Wd.CallArityOk(rest, n, cn), hca0),
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0,
                bool.and_snd(U32.is_lt(off, 2147483648), Wd.CallArityOk(rest, n, cn), hca0), hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.load8{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{False{}, +us} hst0 +ht1:
          pop1_i32(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => r1 => estk => hst_r =>
              step.plain.load8(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, estk, hst_r,
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.flat_load{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{False{}, +us} hst0 +ht1:
          pop1_i32(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => r1 => estk => hst_r =>
              step.plain.flat_load(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, r1, locs, mask, us, tw, tout, estk, hst_r,
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.store{+off} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{True{}, Con{False{}, +us}} hst0 +ht1:
          pop_i32_i64(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => w => r2 => estk => hst_r =>
              step.plain.store(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, off, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout, estk, hst_r,
                bool.and_fst(U32.is_lt(off, 2147483648), Wd.CallArityOk(rest, n, cn), hca0),
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0,
                bool.and_snd(U32.is_lt(off, 2147483648), Wd.CallArityOk(rest, n, cn), hca0), hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{False{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Nil{}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Con{True{}, _}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(off)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.store8{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{True{}, Con{False{}, +us}} hst0 +ht1:
          pop_i32_i64(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => w => r2 => estk => hst_r =>
              step.plain.store8(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout, estk, hst_r,
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{False{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Nil{}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Con{True{}, _}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.flat_store{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{True{}, Con{False{}, +us}} hst0 +ht1:
          pop_i32_i64(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => w => r2 => estk => hst_r =>
              step.plain.flat_store(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, wx, w, r2, locs, mask, us, tw, tout, estk, hst_r,
                hcode, hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{False{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Nil{}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, Con{True{}, _}} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.grow{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{False{}, +us} hst0 +ht1:
          pop1_i32(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => r1 => estk => hst_r =>
              step.plain.grow(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, U32{wx}, r1, locs, mask, us, tw, tout, estk, hst_r, hbss, epages, hc_grow0,
                hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.memory_grow{0}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.flat_grow{} _ hp0 +ht0 +hs0 +hd0 +hca0 hc0:
      match vs hst ht0:
        case Con{False{}, +us} hst0 +ht1:
          pop1_i32(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
              Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), stk, us, hst0,
            wx => r1 => estk => hst_r =>
              step.plain.flat_grow(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws, rest, tail_bs, w_rest, labels,
                d, p, ps, stk, U32{wx}, r1, locs, mask, us, tw, tout, estk, hst_r, hbss, epages, hc_grow1,
                hfs, hnc, hlt, hm, hp_reg, hsr, hgl_t, hlm, hfl, hloc_t, hloc_len, hmn_le,
                hstk, hd_len, hd_le, hp0, ht1, hs0, hd0, hca0, hc0))
        case Nil{} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
        case Con{True{}, _} _ ht1:
          K.none.some(T.Out, StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
            Sx.Wasm.Instr.memory_grow{1}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), tout, ht1)
    case Em.Instr.call{u, _} h0 _ _ _ _ _ _:
      K.ff(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.call{u}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), h0)
    case Em.Instr.jump{f, _} h0 _ _ _ _ _ _:
      K.ff(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.return_call{Wd.Jump.idx(f, n)}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), h0)
    case Em.Instr.goto{t} h0 _ _ _ _ _ _:
      K.ff(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.return_call_indirect{0, t}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), h0)
    case Em.Instr.if{a, b} h0 _ _ _ _ _ _:
      K.ff(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, C.As.code(Lo.Low.code(a, n), Nil{}), C.As.code(Lo.Low.code(b, n), Nil{})}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), h0)
    case Em.Instr.when{a} h0 _ _ _ _ _ _:
      K.ff(StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, n, cn, nf, argc, tab, fx, ws,
        Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, C.As.code(Lo.Low.code(a, n), Nil{}), Nil{}}, rest, tail_bs, w_rest, labels, 1n, stk, locs, mask, tw, tout), h0)

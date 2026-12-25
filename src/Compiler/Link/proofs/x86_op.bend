# Link: X86 opcode simulation (all 29 EmitVM opcodes)
# ====================================================
#
# Proves:
# 1. Stack-frame bounds (FrameStack), SlotAddr ordering, and BelowEq memory trace
#    (preserving CodeSame, MemBytes, GlobRel, FnEntry, LocalsRel, and caller frames)
# 2. Virtual stack slot micro-steps (step.load_slot, step.store_slot) & step.jne_rel8_2
# 3. Bit-vector semantics equivalence (X86 == Wasm for mul32, div_u128, cmp, ge_s, shifts)
# 4. Lockstep simulation for all 29 Em.Opcode cases (step.op)

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/shared/num/int.bend as In
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../../X86/shared/elf.bend as XEl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/access.bend as A
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. Stack-frame bounds, SlotAddr ordering, and BelowEq memory trace
# ------------------------------------------------------------------

def FrameStack(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx) -> Data:
  K.P2(St.Aligned8(rbp),
  K.P2({U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  K.P2({XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
       {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)})))

def vmas.can.stack(e: Mc.Env, +a: Word(64n), +sz: U32, +nr: Bool, +nw: Bool,
  hr: Iv.StackRange(a), hsz: {U32.is_le(sz, 16) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  match e:
    case Mc.Env{bss, lo, hi, _, batch, p0, p1, _, _, _, _, _, _, _, _}:
      Iv.vmas.can.stack_ok(batch, p0, p1, bss, lo, hi, a, sz, nr, nw, hr, hsz)

# Word subtraction and order via symbolic Nat (no big Nat literals)
def nat.le.lt_succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+p 0n: K.ff({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q: nat.le.lt_succ(p, q, h)

def nat.sub.le_l(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+p 0n: K.le.refl(p)
    case 1n++p 1n++q: K.le.trans(Nat.sub(p, q), p, 1n+p, nat.sub.le_l(p, q), K.le.succ(p, p, K.le.refl(p)))

def nat.lt0.false(b: Nat, h: {Nat.is_lt(b, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match b:
    case 0n: h
    case 1n+_: h

def nat.sub.lt_r(a: Nat, b: Nat, c: Nat, hlt: {Nat.is_lt(b, c) == True{} : Bool}, hle: {Nat.is_le(c, a) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(a, c), Nat.sub(a, b)) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, nat.lt0.false(b, hlt))
    case 0n _ 1n+_: K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, hle)
    case 1n+p 0n 0n: K.ff({Nat.is_lt(1n+p, 1n+p) == True{} : Bool}, hlt)
    case 1n++p 0n 1n++r: nat.le.lt_succ(Nat.sub(p, r), p, nat.sub.le_l(p, r))
    case 1n+p 1n+q 0n: K.ff({Nat.is_lt(1n+p, Nat.sub(p, q)) == True{} : Bool}, hlt)
    case 1n+p 1n+q 1n+r: nat.sub.lt_r(p, q, r, hlt, hle)

def nat.sub.le_r(a: Nat, b: Nat, c: Nat, hle: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(a, b)) == True{} : Bool}:
  match a b c:
    case 0n _ _: {==}
    case 1n+p 0n 0n: K.le.refl(p)
    case 1n++p 0n 1n++r: K.le.trans(Nat.sub(p, r), p, 1n+p, nat.sub.le_l(p, r), K.le.succ(p, p, K.le.refl(p)))
    case 1n+p 1n+q 0n: K.ff({Nat.is_le(1n+p, Nat.sub(p, q)) == True{} : Bool}, hle)
    case 1n+p 1n+q 1n+r: nat.sub.le_r(p, q, r, hle)

def nat.sub.ge(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(Nat.add(b, c), a) == True{} : Bool}) ->
  {Nat.is_le(c, Nat.sub(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: K.ff({Nat.is_le(c, 0n) == True{} : Bool}, h)
    case 1n+p 0n: h
    case 1n+p 1n+q: nat.sub.ge(p, q, c, h)

def nat.le.cmp_ge(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: K.ff({False{} == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.le.cmp_ge(p, q, h)

def nat.cmp_ge.le(a: Nat, b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: K.ff({False{} == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.cmp_ge.le(p, q, h)

def word.to_sub(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool}) ->
  {N.to(n, Word.sub(n, a, b)) == Nat.sub(N.to(n, a), N.to(n, b)) : Nat}:
  +hle: {Nat.is_le(N.to(n, b), N.to(n, a)) == True{} : Bool} = (%Q.cmp.to(n, b, a) : {Cmp.is_le(_) == True{} : Bool}; h)
  +esub: {Word.sub(n, a, b) == N.from(n, Nat.sub(N.to(n, a), N.to(n, b))) : Word(n)} =
    (%Q.inc.to(n, a) : {Word.sub(n, _, b) == N.from(n, Nat.sub(N.to(n, a), N.to(n, b))) : Word(n)};
     %Q.inc.to(n, b) : {Word.sub(n, N.from(n, N.to(n, a)), _) == N.from(n, Nat.sub(N.to(n, a), N.to(n, b))) : Word(n)};
     N.sub.le(N.to(n, a), N.to(n, b), n, hle))
  +hf: {N.fits(n, Nat.sub(N.to(n, a), N.to(n, b))) == True{} : Bool} =
    N.fits.le(n, Nat.sub(N.to(n, a), N.to(n, b)), N.to(n, a), nat.sub.le_l(N.to(n, a), N.to(n, b)), A.fits.to(n, a))
  Equal.trans(Nat, N.to(n, Word.sub(n, a, b)), N.to(n, N.from(n, Nat.sub(N.to(n, a), N.to(n, b)))), Nat.sub(N.to(n, a), N.to(n, b)),
    Equal.cong(Word(n), Nat, z => N.to(n, z), Word.sub(n, a, b), N.from(n, Nat.sub(N.to(n, a), N.to(n, b))), esub),
    N.fits.eq(n, Nat.sub(N.to(n, a), N.to(n, b)), hf))

def word.sub.le_l(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(n, Word.sub(n, a, b), a)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, Word.sub(n, a, b), a), Nat.cmp(N.to(n, Word.sub(n, a, b)), N.to(n, a)), Q.cmp.to(n, Word.sub(n, a, b), a)) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.sub(n, a, b)), Nat.sub(N.to(n, a), N.to(n, b)), word.to_sub(n, a, b, h)) : {Cmp.is_le(Nat.cmp(_, N.to(n, a))) == True{} : Bool}
  nat.sub.le_l(N.to(n, a), N.to(n, b))

def word.sub.lt_r(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  +hlt: {Cmp.is_lt(Word.cmp(n, b, c)) == True{} : Bool},
  +hle: {Cmp.is_le(Word.cmp(n, c, a)) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp(n, Word.sub(n, a, c), Word.sub(n, a, b))) == True{} : Bool}:
  +hba: {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool} = Iv.cmp.trans.le(n, b, c, a, Iv.cmp.lt.le(Word.cmp(n, b, c), hlt), hle)
  %Equal.sym(Cmp, Word.cmp(n, Word.sub(n, a, c), Word.sub(n, a, b)), Nat.cmp(N.to(n, Word.sub(n, a, c)), N.to(n, Word.sub(n, a, b))), Q.cmp.to(n, Word.sub(n, a, c), Word.sub(n, a, b))) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.sub(n, a, c)), Nat.sub(N.to(n, a), N.to(n, c)), word.to_sub(n, a, c, hle)) : {Cmp.is_lt(Nat.cmp(_, N.to(n, Word.sub(n, a, b)))) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.sub(n, a, b)), Nat.sub(N.to(n, a), N.to(n, b)), word.to_sub(n, a, b, hba)) : {Cmp.is_lt(Nat.cmp(Nat.sub(N.to(n, a), N.to(n, c)), _)) == True{} : Bool}
  nat.sub.lt_r(N.to(n, a), N.to(n, b), N.to(n, c),
    (%Q.cmp.to(n, b, c) : {Cmp.is_lt(_) == True{} : Bool}; hlt),
    (%Q.cmp.to(n, c, a) : {Cmp.is_le(_) == True{} : Bool}; hle))

def word.sub.le_r(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  +hbc: {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool},
  +hca: {Cmp.is_le(Word.cmp(n, c, a)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(n, Word.sub(n, a, c), Word.sub(n, a, b))) == True{} : Bool}:
  +hba: {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool} = Iv.cmp.trans.le(n, b, c, a, hbc, hca)
  %Equal.sym(Cmp, Word.cmp(n, Word.sub(n, a, c), Word.sub(n, a, b)), Nat.cmp(N.to(n, Word.sub(n, a, c)), N.to(n, Word.sub(n, a, b))), Q.cmp.to(n, Word.sub(n, a, c), Word.sub(n, a, b))) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.sub(n, a, c)), Nat.sub(N.to(n, a), N.to(n, c)), word.to_sub(n, a, c, hca)) : {Cmp.is_le(Nat.cmp(_, N.to(n, Word.sub(n, a, b)))) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.sub(n, a, b)), Nat.sub(N.to(n, a), N.to(n, b)), word.to_sub(n, a, b, hba)) : {Cmp.is_le(Nat.cmp(Nat.sub(N.to(n, a), N.to(n, c)), _)) == True{} : Bool}
  nat.sub.le_r(N.to(n, a), N.to(n, b), N.to(n, c), (%Q.cmp.to(n, b, c) : {Cmp.is_le(_) == True{} : Bool}; hbc))

# SlotOff(s) = 8 * s as 64-bit word
def SlotOff(+s: U32) -> Word(64n):
  H.W64(U32.shrn(s, 29n), U32.shln(s, 3n))

def shrn29.le7.bits(b0: Bool, b1: Bool, b2: Bool) ->
  {Cmp.is_le(Word.cmp(3n, WCon{b0, WCon{b1, WCon{b2, WNil{}}}}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}})) == True{} : Bool}:
  match b0 b1 b2:
    case False{} False{} False{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} False{}: {==}
    case True{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} True{}: {==}

def shrn29.hi3(w: Word(32n)) ->
  {H.bits(U32.shrn(U32{w}, 29n)) == W.cat(3n, 29n, Sd.Word.high(29n, 3n, w), Word.zero(29n)) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def shrn29.le7.go(h3: Word(3n)) ->
  {Cmp.is_le(W.seq(Word.cmp(29n, Word.zero(29n), Word.zero(29n)), Word.cmp(3n, h3, W.ones(3n)))) == True{} : Bool}:
  match h3:
    case WCon{b0, WCon{b1, WCon{b2, WNil{}}}}: shrn29.le7.bits(b0, b1, b2)

def shrn29.le7(s: U32) -> {U32.is_le(U32.shrn(s, 29n), 7) == True{} : Bool}:
  match s:
    case U32{+w}:
      +h3 = Sd.Word.high(29n, 3n, w)
      %Equal.sym(Word(32n), H.bits(U32.shrn(U32{w}, 29n)), W.cat(3n, 29n, h3, Word.zero(29n)), shrn29.hi3(w)) :
        {Cmp.is_le(Word.cmp(32n, _, H.bits(7))) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, W.cat(3n, 29n, h3, Word.zero(29n)), W.cat(3n, 29n, W.ones(3n), Word.zero(29n))),
        W.seq(Word.cmp(29n, Word.zero(29n), Word.zero(29n)), Word.cmp(3n, h3, W.ones(3n))),
        W.cmp.cat(3n, 29n, h3, W.ones(3n), Word.zero(29n), Word.zero(29n))) : {Cmp.is_le(_) == True{} : Bool}
      shrn29.le7.go(h3)

def u32.ge.to_le(a: U32, b: U32, h: {U32.is_ge(a, b) == True{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : {Cmp.is_le(_) == True{} : Bool}
      nat.cmp_ge.le(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, x, y) : {Cmp.is_ge(_) == True{} : Bool}; h))

def u32.le.to_ge(a: U32, b: U32, h: {U32.is_le(b, a) == True{} : Bool}) -> {U32.is_ge(a, b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)) : {Cmp.is_ge(_) == True{} : Bool}
      nat.le.cmp_ge(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, y, x) : {Cmp.is_le(_) == True{} : Bool}; h))

def u32.le.trans(+a: U32, +b: U32, +c: U32, hab: {U32.is_le(a, b) == True{} : Bool}, hbc: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}: Iv.cmp.trans.le(32n, x, y, z, hab, hbc)

def slot_off.lt_rbp(+rbp: Word(64n), +s: U32, hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}) ->
  {XW.U64.le_u(SlotOff(s), rbp) == True{} : Bool}:
  +hs7 = shrn29.le7(s)
  +h28: {U32.is_le(28681, St.Hi(rbp)) == True{} : Bool} = u32.ge.to_le(St.Hi(rbp), 28681, hhi)
  +hlt: {U32.is_lt(St.Hi(SlotOff(s)), St.Hi(rbp)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(SlotOff(s)), U32.shrn(s, 29n), H.hi.of(U32.shrn(s, 29n), U32.shln(s, 3n))) : {U32.is_lt(_, St.Hi(rbp)) == True{} : Bool};
     Q.lt.le.trans(U32.shrn(s, 29n), 28681, St.Hi(rbp), Q.le.lt.trans(U32.shrn(s, 29n), 7, 28681, hs7, {==}), h28))
  XMm.u64.le.of_hi_lt(SlotOff(s), rbp, hlt)

def slot_addr.le_rbp(+rbp: Word(64n), +s: U32, hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}) ->
  {XW.U64.le_u(Iv.SlotAddr(rbp, s), rbp) == True{} : Bool}:
  word.sub.le_l(64n, rbp, SlotOff(s), slot_off.lt_rbp(rbp, s, hhi))

def slot_off.cat(w: Word(32n)) ->
  {SlotOff(U32{w}) == W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w, Word.zero(29n))) : Word(64n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def slot_off.cmp(s1: U32, s2: U32) -> {Word.cmp(64n, SlotOff(s1), SlotOff(s2)) == U32.cmp(s1, s2) : Cmp}:
  match s1 s2:
    case U32{+w1} U32{+w2}:
      %Equal.sym(Word(64n), SlotOff(U32{w1}), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w1, Word.zero(29n))), slot_off.cat(w1)) :
        {Word.cmp(64n, _, SlotOff(U32{w2})) == Word.cmp(32n, w1, w2) : Cmp}
      %Equal.sym(Word(64n), SlotOff(U32{w2}), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w2, Word.zero(29n))), slot_off.cat(w2)) :
        {Word.cmp(64n, W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w1, Word.zero(29n))), _) == Word.cmp(32n, w1, w2) : Cmp}
      Equal.trans(Cmp,
        Word.cmp(64n, W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w1, Word.zero(29n))), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, w2, Word.zero(29n)))),
        W.seq(Word.cmp(61n, W.cat(32n, 29n, w1, Word.zero(29n)), W.cat(32n, 29n, w2, Word.zero(29n))), EQ{}),
        Word.cmp(32n, w1, w2),
        W.cmp.cat(3n, 61n, Word.zero(3n), Word.zero(3n), W.cat(32n, 29n, w1, Word.zero(29n)), W.cat(32n, 29n, w2, Word.zero(29n))),
        Equal.trans(Cmp,
          W.seq(Word.cmp(61n, W.cat(32n, 29n, w1, Word.zero(29n)), W.cat(32n, 29n, w2, Word.zero(29n))), EQ{}),
          Word.cmp(61n, W.cat(32n, 29n, w1, Word.zero(29n)), W.cat(32n, 29n, w2, Word.zero(29n))),
          Word.cmp(32n, w1, w2),
          Iv.seq.eq.r(Word.cmp(61n, W.cat(32n, 29n, w1, Word.zero(29n)), W.cat(32n, 29n, w2, Word.zero(29n)))),
          W.cmp.cat(32n, 29n, w1, w2, Word.zero(29n), Word.zero(29n))))

def slot_addr.lt_of_gt(+rbp: Word(64n), +s1: U32, +s2: U32,
  hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hlt: {U32.is_lt(s1, s2) == True{} : Bool}) ->
  {XW.U64.lt_u(Iv.SlotAddr(rbp, s2), Iv.SlotAddr(rbp, s1)) == True{} : Bool}:
  word.sub.lt_r(64n, rbp, SlotOff(s1), SlotOff(s2),
    (%Equal.sym(Cmp, Word.cmp(64n, SlotOff(s1), SlotOff(s2)), U32.cmp(s1, s2), slot_off.cmp(s1, s2)) : {Cmp.is_lt(_) == True{} : Bool}; hlt),
    slot_off.lt_rbp(rbp, s2, hhi))

def slot_addr.le_of_ge(+rbp: Word(64n), +s1: U32, +s2: U32,
  hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hle: {U32.is_le(s1, s2) == True{} : Bool}) ->
  {XW.U64.le_u(Iv.SlotAddr(rbp, s2), Iv.SlotAddr(rbp, s1)) == True{} : Bool}:
  word.sub.le_r(64n, rbp, SlotOff(s1), SlotOff(s2),
    (%Equal.sym(Cmp, Word.cmp(64n, SlotOff(s1), SlotOff(s2)), U32.cmp(s1, s2), slot_off.cmp(s1, s2)) : {Cmp.is_le(_) == True{} : Bool}; hle),
    slot_off.lt_rbp(rbp, s2, hhi))

# Pure bit-vector Hi(SlotAddr(rbp, s)) >= 28673 from Hi(rbp) >= 28681
def u32.from_to(x: U32) -> {U.U(N.to(32n, H.bits(x))) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U.U(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, U32{w},
        N.u32.from(N.to(32n, w)),
        Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def bool.not.false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: K.ft({False{} == True{} : Bool}, h)

def u32.cmp.bits(a: U32, b: U32) -> {U32.cmp(a, b) == Word.cmp(32n, H.bits(a), H.bits(b)) : Cmp}:
  match a b:
    case U32{_} U32{_}: {==}

def u32.to_nat.bits(x: U32) -> {U32.to_nat(x) == N.to(32n, H.bits(x)) : Nat}:
  match x:
    case U32{_}: {==}

def u32.add.fits(+b: U32, +c: U32, hnc: {H.carry(b, c) == False{} : Bool}) ->
  {N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))) == True{} : Bool}:
  +h1 = U.carry(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)), A.fits.to(32n, H.bits(b)), A.fits.to(32n, H.bits(c)))
  +h2: {H.carry(b, c) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))) : Bool} =
    (%u32.from_to(c) : {H.carry(b, _) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))) : Bool};
     %u32.from_to(b) : {H.carry(_, U.U(N.to(32n, H.bits(c)))) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))) : Bool}; h1)
  bool.not.false(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))),
    Equal.trans(Bool, Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))), H.carry(b, c), False{},
      Equal.sym(Bool, H.carry(b, c), Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))), h2), hnc))

def u32.add.to_nat(+b: U32, +c: U32, hnc: {H.carry(b, c) == False{} : Bool}) ->
  {N.to(32n, H.bits(U32.add(b, c))) == Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))) : Nat}:
  +ea: {U32.add(b, c) == U32{N.from(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))} : U32} =
    Equal.trans(U32, U32.add(b, c), U.U(Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))),
      U32{N.from(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))},
      (%u32.from_to(c) : {U32.add(b, _) == U.U(Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))) : U32};
       %u32.from_to(b) : {U32.add(_, U.U(N.to(32n, H.bits(c)))) == U.U(Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))) : U32};
       U.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))),
      N.u32.from(Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c)))))
  Equal.trans(Nat, N.to(32n, H.bits(U32.add(b, c))), N.to(32n, N.from(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))),
    Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))),
    Equal.cong(U32, Nat, z => N.to(32n, H.bits(z)), U32.add(b, c), U32{N.from(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))))}, ea),
    N.fits.eq(32n, Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))), u32.add.fits(b, c, hnc)))

def u32.sub_ge_nat(+a: U32, +b: U32, +c: U32, +hadd: {U32.is_le(U32.add(b, c), a) == True{} : Bool},
  +hnc: {H.carry(b, c) == False{} : Bool}) -> {U32.is_ge(U32.sub(a, b), c) == True{} : Bool}:
  +hn_bc = u32.add.to_nat(b, c, hnc)
  +hadd_w: {Cmp.is_le(Word.cmp(32n, H.bits(U32.add(b, c)), H.bits(a))) == True{} : Bool} =
    (%u32.cmp.bits(U32.add(b, c), a) : {Cmp.is_le(_) == True{} : Bool}; hadd)
  +hle_n: {Nat.is_le(Nat.add(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))), N.to(32n, H.bits(a))) == True{} : Bool} =
    (%hn_bc : {Nat.is_le(_, N.to(32n, H.bits(a))) == True{} : Bool};
     %Q.cmp.to(32n, H.bits(U32.add(b, c)), H.bits(a)) : {Cmp.is_le(_) == True{} : Bool}; hadd_w)
  +hba: {U32.is_le(b, a) == True{} : Bool} =
    u32.le.trans(b, U32.add(b, c), a, u32.ge.to_le(U32.add(b, c), b, XMm.u32.add.ge_l(b, c, hnc)), hadd)
  +hba_w: {Cmp.is_le(Word.cmp(32n, H.bits(b), H.bits(a))) == True{} : Bool} =
    (%u32.cmp.bits(b, a) : {Cmp.is_le(_) == True{} : Bool}; hba)
  u32.le.to_ge(U32.sub(a, b), c,
    (%Equal.sym(Cmp, U32.cmp(c, U32.sub(a, b)), Word.cmp(32n, H.bits(c), H.bits(U32.sub(a, b))), u32.cmp.bits(c, U32.sub(a, b))) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(32n, H.bits(c), H.bits(U32.sub(a, b))), Nat.cmp(N.to(32n, H.bits(c)), N.to(32n, H.bits(U32.sub(a, b)))), Q.cmp.to(32n, H.bits(c), H.bits(U32.sub(a, b)))) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Word(32n), H.bits(U32.sub(a, b)), Word.sub(32n, H.bits(a), H.bits(b)), Iv.u32.sub.bits(a, b)) : {Cmp.is_le(Nat.cmp(N.to(32n, H.bits(c)), N.to(32n, _))) == True{} : Bool};
     %Equal.sym(Nat, N.to(32n, Word.sub(32n, H.bits(a), H.bits(b))), Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))), word.to_sub(32n, H.bits(a), H.bits(b), hba_w)) :
       {Nat.is_le(N.to(32n, H.bits(c)), _) == True{} : Bool};
     nat.sub.ge(N.to(32n, H.bits(a)), N.to(32n, H.bits(b)), N.to(32n, H.bits(c)), hle_n)))

# Helper: minus(h, b, False) == U32.sub(h, U32.inc(b))
def u32.sub.inc.eq(h: U32, b: U32) -> {U32{Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))} == U32.sub(h, U32.inc(b)) : U32}:
  match h b:
    case U32{_} U32{_}: {==}

def minus.f.eq(+h: U32, +b: U32, hb: {U32.is_le(b, 7) == True{} : Bool}) -> {H.minus(h, b, False{}) == U32.sub(h, U32.inc(b)) : U32}:
  +e0: {Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}) == Word.sub(32n, Word.sub(32n, H.bits(h), H.bits(b)), H.bits(1)) : Word(32n)} =
    Equal.trans(Word(32n),
      Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}),
      Word.sub(32n, Word.adc(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), H.bits(1), False{}, False{}), H.bits(1)),
      Word.sub(32n, Word.sub(32n, H.bits(h), H.bits(b)), H.bits(1)),
      Equal.sym(Word(32n), Word.sub(32n, Word.adc(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), H.bits(1), False{}, False{}), H.bits(1)),
        Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), N.add.sub(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), H.bits(1), False{})),
      Equal.cong(Word(32n), Word(32n), z => Word.sub(32n, z, H.bits(1)),
        Word.add(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), H.bits(1)),
        Word.sub(32n, H.bits(h), H.bits(b)),
        Equal.trans(Word(32n),
          Word.add(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), H.bits(1)),
          Word.inc(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{})),
          Word.sub(32n, H.bits(h), H.bits(b)),
          Equal.trans(Word(32n),
            Word.add(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.inc(32n, Word.zero(32n))),
            Word.inc(32n, Word.add(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.zero(32n))),
            Word.inc(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{})),
            St.add.inc.r(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.zero(32n)),
            Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z), Word.add(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.zero(32n)),
              Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), W.adc.zero(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{})))),
          Equal.trans(Word(32n),
            Word.inc(32n, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{})),
            Word.inc(32n, Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, False{})),
            Word.sub(32n, H.bits(h), H.bits(b)),
            Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z),
              Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, False{}),
              Iv.adc.sub_to_not(32n, H.bits(h), H.bits(b), False{})),
            Equal.trans(Word(32n),
              Word.inc(32n, Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, False{})),
              Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, True{}),
              Word.sub(32n, H.bits(h), H.bits(b)),
              Equal.sym(Word(32n), Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, True{}),
                Word.inc(32n, Word.add(32n, H.bits(h), Word.not(32n, H.bits(b)))), Iv.adc.true.is_inc(32n, H.bits(h), Word.not(32n, H.bits(b)))),
              Equal.sym(Word(32n), Word.sub(32n, H.bits(h), H.bits(b)), Word.adc(32n, H.bits(h), Word.not(32n, H.bits(b)), False{}, True{}),
                Iv.adc.sub_to_not(32n, H.bits(h), H.bits(b), True{})))))))
  +e1: {Word.sub(32n, Word.sub(32n, H.bits(h), H.bits(b)), H.bits(1)) == Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))) : Word(32n)} =
    Equal.trans(Word(32n),
      Word.sub(32n, Word.sub(32n, H.bits(h), H.bits(b)), H.bits(1)),
      Word.sub(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(1)),
      Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))),
      Equal.cong(Word(32n), Word(32n), z => Word.sub(32n, z, H.bits(1)),
        Word.sub(32n, H.bits(h), H.bits(b)), Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)),
        Equal.sym(Word(32n), Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), Word.sub(32n, H.bits(h), H.bits(b)),
          Equal.trans(Word(32n),
            Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)),
            Word.sub(32n, Word.add(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(b)), H.bits(b)),
            Word.sub(32n, H.bits(h), H.bits(b)),
            Equal.sym(Word(32n), Word.sub(32n, Word.add(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(b)), H.bits(b)),
              Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)),
              N.add.sub(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(b), False{})),
            Equal.cong(Word(32n), Word(32n), z => Word.sub(32n, z, H.bits(b)),
              Word.add(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(b)), H.bits(h),
              Equal.trans(Word(32n),
                Word.add(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)), H.bits(b)),
                Word.add(32n, Word.inc(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))), H.bits(b)),
                H.bits(h),
                Equal.cong(Word(32n), Word(32n), z => Word.add(32n, z, H.bits(b)),
                  Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1)),
                  Word.inc(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))),
                  Equal.trans(Word(32n),
                    Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.inc(32n, Word.zero(32n))),
                    Word.inc(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.zero(32n))),
                    Word.inc(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))),
                    St.add.inc.r(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.zero(32n)),
                    Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z), Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.zero(32n)),
                      Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), W.adc.zero(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))))))),
                Equal.trans(Word(32n),
                  Word.add(32n, Word.inc(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))), H.bits(b)),
                  Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.inc(32n, H.bits(b))),
                  H.bits(h),
                  Equal.trans(Word(32n),
                    Word.add(32n, Word.inc(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))), H.bits(b)),
                    Word.inc(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(b))),
                    Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.inc(32n, H.bits(b))),
                    N.inc.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(b)),
                    Equal.sym(Word(32n), Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), Word.inc(32n, H.bits(b))),
                      Word.inc(32n, Word.add(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(b))),
                      St.add.inc.r(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(b)))),
                  N.sub.add(32n, H.bits(h), Word.inc(32n, H.bits(b)), True{}))))))),
      N.add.sub(32n, Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), H.bits(1), False{}))
  Equal.trans(U32, H.minus(h, b, False{}), U32{Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b)))}, U32.sub(h, U32.inc(b)),
    Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))),
      Equal.trans(Word(32n), Word.adc(32n, H.bits(h), H.bits(b), True{}, False{}), Word.sub(32n, Word.sub(32n, H.bits(h), H.bits(b)), H.bits(1)),
        Word.sub(32n, H.bits(h), Word.inc(32n, H.bits(b))), e0, e1)),
    u32.sub.inc.eq(h, b))

def le7.elim.go(P: U32 -> Type, low: Word(3n),
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7)) ->
  P(U32{W.cat(3n, 29n, low, Word.zero(29n))}):
  match low:
    case WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}: p0
    case WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}: p1
    case WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}: p2
    case WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}: p3
    case WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}: p4
    case WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}: p5
    case WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}: p6
    case WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}: p7

def le7.elim(P: U32 -> Type, b: U32, hb: {U32.is_le(b, 7) == True{} : Bool},
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7)) -> P(b):
  match b:
    case U32{+w}:
      +hz: {Sd.Word.high(3n, 29n, w) == Word.zero(29n) : Word(29n)} = XMm.le_pad_zero(3n, 29n, w, W.ones(3n), hb)
      +ew: {W.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Word.zero(29n)) == w : Word(32n)} =
        (%hz : {W.cat(3n, 29n, Sd.Word.low(3n, 29n, w), _) == w : Word(32n)}; W.cat.eta(3n, 29n, w))
      %ew : P(U32{_})
      le7.elim.go(P, Sd.Word.low(3n, 29n, w), p0, p1, p2, p3, p4, p5, p6, p7)

def minus.hi_ge(ge: Bool, +h: U32, +b: U32, +hhi: {U32.is_ge(h, 28681) == True{} : Bool}, +hb: {U32.is_le(b, 7) == True{} : Bool}) ->
  {U32.is_ge(H.minus(h, b, ge), 28673) == True{} : Bool}:
  match ge:
    case True{}:
      +h28 = u32.ge.to_le(h, 28681, hhi)
      %Equal.sym(U32, H.minus(h, b, True{}), U32.sub(h, b), H.minus.t(h, b)) : {U32.is_ge(_, 28673) == True{} : Bool}
      le7.elim(u => {U32.is_ge(U32.sub(h, u), 28673) == True{} : Bool}, b, hb,
        u32.sub_ge_nat(h, 0, 28673, u32.le.trans(28673, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 1, 28673, u32.le.trans(28674, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 2, 28673, u32.le.trans(28675, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 3, 28673, u32.le.trans(28676, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 4, 28673, u32.le.trans(28677, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 5, 28673, u32.le.trans(28678, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 6, 28673, u32.le.trans(28679, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 7, 28673, u32.le.trans(28680, 28681, h, {==}, h28), {==}))
    case False{}:
      +h28 = u32.ge.to_le(h, 28681, hhi)
      %Equal.sym(U32, H.minus(h, b, False{}), U32.sub(h, U32.inc(b)), minus.f.eq(h, b, hb)) : {U32.is_ge(_, 28673) == True{} : Bool}
      le7.elim(u => {U32.is_ge(U32.sub(h, U32.inc(u)), 28673) == True{} : Bool}, b, hb,
        u32.sub_ge_nat(h, 1, 28673, u32.le.trans(28674, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 2, 28673, u32.le.trans(28675, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 3, 28673, u32.le.trans(28676, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 4, 28673, u32.le.trans(28677, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 5, 28673, u32.le.trans(28678, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 6, 28673, u32.le.trans(28679, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 7, 28673, u32.le.trans(28680, 28681, h, {==}, h28), {==}),
        u32.sub_ge_nat(h, 8, 28673, u32.le.trans(28681, 28681, h, {==}, h28), {==}))

def slot_addr.hi_ge(+rbp: Word(64n), +s: U32, hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Iv.SlotAddr(rbp, s)), 28673) == True{} : Bool}:
  +e1: {Iv.SlotAddr(rbp, s) == H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))) : Word(64n)} =
    (%H.eta(rbp) : {Word.sub(64n, _, SlotOff(s)) == H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))) : Word(64n)};
     H.sub(St.Hi(rbp), St.Lo(rbp), U32.shrn(s, 29n), U32.shln(s, 3n)))
  +eh: {St.Hi(Iv.SlotAddr(rbp, s)) == H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))) : U32} =
    Equal.trans(U32, St.Hi(Iv.SlotAddr(rbp, s)),
      St.Hi(H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n)))),
      H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Iv.SlotAddr(rbp, s),
        H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))), e1),
      H.hi.of(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))))
  %Equal.sym(U32, St.Hi(Iv.SlotAddr(rbp, s)), H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), eh) : {U32.is_ge(_, 28673) == True{} : Bool}
  minus.hi_ge(U32.is_ge(St.Lo(rbp), U32.shln(s, 3n)), St.Hi(rbp), U32.shrn(s, 29n), hhi, shrn29.le7(s))

def slot_addr.stack_range(+rbp: Word(64n), +s: U32,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool}) ->
  Iv.StackRange(Iv.SlotAddr(rbp, s)):
  +hg73 = slot_addr.hi_ge(rbp, s, hhi)
  +hg72: {U32.is_ge(St.Hi(Iv.SlotAddr(rbp, s)), 28672) == True{} : Bool} =
    u32.le.to_ge(St.Hi(Iv.SlotAddr(rbp, s)), 28672, u32.le.trans(28672, 28673, St.Hi(Iv.SlotAddr(rbp, s)), {==}, u32.ge.to_le(St.Hi(Iv.SlotAddr(rbp, s)), 28673, hg73)))
  (hg72, Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp, s), rbp, XEl.Stack.rsp(), slot_addr.le_rbp(rbp, s, hhi), hle))

# Sub-8 / sub-16 below rsp (used by div.slow push/pop)
def minus0.hi_ge(ge: Bool, +h: U32, +hhi: {U32.is_ge(h, 28673) == True{} : Bool}) ->
  {U32.is_ge(H.minus(h, 0, ge), 28672) == True{} : Bool}:
  match ge:
    case True{}:
      +h73 = u32.ge.to_le(h, 28673, hhi)
      %Equal.sym(U32, H.minus(h, 0, True{}), U32.sub(h, 0), H.minus.t(h, 0)) : {U32.is_ge(_, 28672) == True{} : Bool}
      u32.sub_ge_nat(h, 0, 28672, u32.le.trans(28672, 28673, h, {==}, h73), {==})
    case False{}:
      +h73 = u32.ge.to_le(h, 28673, hhi)
      %Equal.sym(U32, H.minus(h, 0, False{}), U32.sub(h, 1), minus.f.eq(h, 0, {==})) : {U32.is_ge(_, 28672) == True{} : Bool}
      u32.sub_ge_nat(h, 1, 28672, u32.le.trans(28673, 28673, h, {==}, h73), {==})

def sub_small.stack_range(+a: Word(64n), +k: U32,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool}) ->
  K.P2(Iv.StackRange(Word.sub(64n, a, H.W64(0, k))), {XW.U64.le_u(Word.sub(64n, a, H.W64(0, k)), a) == True{} : Bool}):
  +hk_lt_a: {XW.U64.le_u(H.W64(0, k), a) == True{} : Bool} =
    XMm.u64.le.of_hi_lt(H.W64(0, k), a,
      (%Equal.sym(U32, St.Hi(H.W64(0, k)), 0, H.hi.of(0, k)) : {U32.is_lt(_, St.Hi(a)) == True{} : Bool};
       Q.lt.le.trans(0, 28673, St.Hi(a), {==}, u32.ge.to_le(St.Hi(a), 28673, hhi))))
  +hle_a = word.sub.le_l(64n, a, H.W64(0, k), hk_lt_a)
  +es: {Word.sub(64n, a, H.W64(0, k)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)) : Word(64n)} =
    (%H.eta(a) : {Word.sub(64n, _, H.W64(0, k)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)) : Word(64n)};
     H.sub(St.Hi(a), St.Lo(a), 0, k))
  +eh: {St.Hi(Word.sub(64n, a, H.W64(0, k))) == H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)) : U32} =
    Equal.trans(U32, St.Hi(Word.sub(64n, a, H.W64(0, k))),
      St.Hi(H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k))),
      H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.sub(64n, a, H.W64(0, k)), H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)), es),
      H.hi.of(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)))
  +hg72: {U32.is_ge(St.Hi(Word.sub(64n, a, H.W64(0, k))), 28672) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(Word.sub(64n, a, H.W64(0, k))), H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), eh) : {U32.is_ge(_, 28672) == True{} : Bool};
     minus0.hi_ge(U32.is_ge(St.Lo(a), k), St.Hi(a), hhi))
  ((hg72, Iv.cmp.trans.le(64n, Word.sub(64n, a, H.W64(0, k)), a, XEl.Stack.rsp(), hle_a, hle)), hle_a)

def sub_small.lt(+a: Word(64n), +k: U32,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hk_pos: {U32.is_lt(0, k) == True{} : Bool}) ->
  {XW.U64.lt_u(Word.sub(64n, a, H.W64(0, k)), a) == True{} : Bool}:
  +hk_lt_a: {XW.U64.le_u(H.W64(0, k), a) == True{} : Bool} =
    XMm.u64.le.of_hi_lt(H.W64(0, k), a,
      (%Equal.sym(U32, St.Hi(H.W64(0, k)), 0, H.hi.of(0, k)) : {U32.is_lt(_, St.Hi(a)) == True{} : Bool};
       Q.lt.le.trans(0, 28673, St.Hi(a), {==}, u32.ge.to_le(St.Hi(a), 28673, hhi))))
  +h0k: {XW.U64.lt_u(Word.zero(64n), H.W64(0, k)) == True{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(64n, H.W64(0, 0), H.W64(0, k)), W.seq(EQ{}, U32.cmp(0, k)), H.cmp(0, 0, 0, k)) : {Cmp.is_lt(_) == True{} : Bool}; hk_pos)
  %W.sbc.zero(64n, a) : {XW.U64.lt_u(Word.sub(64n, a, H.W64(0, k)), _) == True{} : Bool}
  word.sub.lt_r(64n, a, Word.zero(64n), H.W64(0, k), h0k, hk_lt_a)

def sub8.sub8(+a: Word(64n)) -> {Word.sub(64n, Word.sub(64n, a, H.W64(0, 8)), H.W64(0, 8)) == Word.sub(64n, a, H.W64(0, 16)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.sub(64n, Word.sub(64n, a, H.W64(0, 8)), H.W64(0, 8)),
    Word.sub(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8)),
    Word.sub(64n, a, H.W64(0, 16)),
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)),
      Word.sub(64n, a, H.W64(0, 8)), Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)),
      Equal.sym(Word(64n), Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), Word.sub(64n, a, H.W64(0, 8)),
        Equal.trans(Word(64n),
          Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)),
          Word.sub(64n, Word.add(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8)), H.W64(0, 8)),
          Word.sub(64n, a, H.W64(0, 8)),
          Equal.sym(Word(64n), Word.sub(64n, Word.add(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8)), H.W64(0, 8)),
            Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)),
            N.add.sub(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8), False{})),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)),
            Word.add(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8)), a,
            Equal.trans(Word(64n),
              Word.add(64n, Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8)), H.W64(0, 8)),
              Word.add(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 16)),
              a,
              Mc.add.rip.assoc(Word.sub(64n, a, H.W64(0, 16)), 8n, 8n),
              N.sub.add(64n, a, H.W64(0, 16), True{})))))),
    N.add.sub(64n, Word.sub(64n, a, H.W64(0, 16)), H.W64(0, 8), False{}))

# BelowTrace / BelowEq: x1 differs from x0 ONLY by aligned-8 stack writes at addr <= bound
type BelowTrace<-x0: XM.Bytes, -bound: Word(64n)> is Data:
  BelowTrace.refl{}
  BelowTrace.store{addr: Word(64n), w: Word(64n),
    ha: St.Aligned8(addr),
    hr: Iv.StackRange(addr),
    hle: {XW.U64.le_u(addr, bound) == True{} : Bool},
    prev: BelowTrace<x0, bound>}

def BelowTrace.m(+x0: XM.Bytes, -bound: Word(64n), t: BelowTrace<x0, bound>) -> XM.Bytes:
  match t:
    case BelowTrace.refl{}: x0
    case BelowTrace.store{addr, w, _, _, _, prev}: St.Bytes.store64(BelowTrace.m(x0, bound, prev), addr, w)

def BelowEq(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n)) -> Data:
  Sigma<&2, &2, BelowTrace<x0, bound>, t => {BelowTrace.m(x0, bound, t) == x1 : XM.Bytes}>

def below.refl(+x0: XM.Bytes, +bound: Word(64n)) -> BelowEq(x0, x0, bound):
  (BelowTrace.refl{}, {==})

def below.store(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +addr: Word(64n), +w: Word(64n),
  hb: BelowEq(x0, x1, bound), ha: St.Aligned8(addr), hr: Iv.StackRange(addr), hle: {XW.U64.le_u(addr, bound) == True{} : Bool}) ->
  BelowEq(x0, St.Bytes.store64(x1, addr, w), bound):
  (t, e) = hb
  (BelowTrace.store{addr, w, ha, hr, hle, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, addr, w), BelowTrace.m(x0, bound, t), x1, e))

def below_trace.widen.step(+x0: XM.Bytes, +b1: Word(64n), +b2: Word(64n), +h12: {XW.U64.le_u(b1, b2) == True{} : Bool},
  +addr: Word(64n), +w: Word(64n), ha: St.Aligned8(addr), hr: Iv.StackRange(addr), hle: {XW.U64.le_u(addr, b1) == True{} : Bool},
  +prev: BelowTrace<x0, b1>,
  ih: Sigma<&2, &2, BelowTrace<x0, b2>, t2 => {BelowTrace.m(x0, b2, t2) == BelowTrace.m(x0, b1, prev) : XM.Bytes}>) ->
  Sigma<&2, &2, BelowTrace<x0, b2>, t2 => {BelowTrace.m(x0, b2, t2) == St.Bytes.store64(BelowTrace.m(x0, b1, prev), addr, w) : XM.Bytes}>:
  (t2, e2) = ih
  (BelowTrace.store{addr, w, ha, hr, Iv.cmp.trans.le(64n, addr, b1, b2, hle, h12), t2},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, addr, w), BelowTrace.m(x0, b2, t2), BelowTrace.m(x0, b1, prev), e2))

def below_trace.widen(+x0: XM.Bytes, +b1: Word(64n), +b2: Word(64n), +h12: {XW.U64.le_u(b1, b2) == True{} : Bool},
  t: BelowTrace<x0, b1>) ->
  Sigma<&2, &2, BelowTrace<x0, b2>, t2 => {BelowTrace.m(x0, b2, t2) == BelowTrace.m(x0, b1, t) : XM.Bytes}>:
  match t:
    case BelowTrace.refl{}: (BelowTrace.refl{}, {==})
    case BelowTrace.store{+addr, +w, ha, hr, hle, +prev}:
      below_trace.widen.step(x0, b1, b2, h12, addr, w, ha, hr, hle, prev, below_trace.widen(x0, b1, b2, h12, prev))

def below.widen.go(+x0: XM.Bytes, +x1: XM.Bytes, +b1: Word(64n), +b2: Word(64n), +t: BelowTrace<x0, b1>,
  e: {BelowTrace.m(x0, b1, t) == x1 : XM.Bytes},
  w: Sigma<&2, &2, BelowTrace<x0, b2>, t2 => {BelowTrace.m(x0, b2, t2) == BelowTrace.m(x0, b1, t) : XM.Bytes}>) ->
  BelowEq(x0, x1, b2):
  (t2, e2) = w
  (t2, Equal.trans(XM.Bytes, BelowTrace.m(x0, b2, t2), BelowTrace.m(x0, b1, t), x1, e2, e))

def below.widen(+x0: XM.Bytes, +x1: XM.Bytes, +b1: Word(64n), +b2: Word(64n),
  h12: {XW.U64.le_u(b1, b2) == True{} : Bool}, hb: BelowEq(x0, x1, b1)) -> BelowEq(x0, x1, b2):
  (+t, e) = hb
  below.widen.go(x0, x1, b1, b2, t, e, below_trace.widen(x0, b1, b2, h12, t))

def below_trace.cat.step(+x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n),
  +addr: Word(64n), +w: Word(64n), ha: St.Aligned8(addr), hr: Iv.StackRange(addr), hle: {XW.U64.le_u(addr, b) == True{} : Bool},
  +prev: BelowTrace<x1, b>,
  ih: Sigma<&2, &2, BelowTrace<x0, b>, tp => {BelowTrace.m(x0, b, tp) == BelowTrace.m(x1, b, prev) : XM.Bytes}>) ->
  Sigma<&2, &2, BelowTrace<x0, b>, t => {BelowTrace.m(x0, b, t) == St.Bytes.store64(BelowTrace.m(x1, b, prev), addr, w) : XM.Bytes}>:
  (tp, ep) = ih
  (BelowTrace.store{addr, w, ha, hr, hle, tp},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, addr, w), BelowTrace.m(x0, b, tp), BelowTrace.m(x1, b, prev), ep))

def below_trace.cat(+x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +t1: BelowTrace<x0, b>, +e1: {BelowTrace.m(x0, b, t1) == x1 : XM.Bytes},
  t2: BelowTrace<x1, b>) ->
  Sigma<&2, &2, BelowTrace<x0, b>, t => {BelowTrace.m(x0, b, t) == BelowTrace.m(x1, b, t2) : XM.Bytes}>:
  match t2:
    case BelowTrace.refl{}: (t1, e1)
    case BelowTrace.store{+addr, +w, ha, hr, hle, +prev}:
      below_trace.cat.step(x0, x1, b, addr, w, ha, hr, hle, prev, below_trace.cat(x0, x1, b, t1, e1, prev))

def below.trans.go(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +b: Word(64n), +t2: BelowTrace<x1, b>,
  e2: {BelowTrace.m(x1, b, t2) == x2 : XM.Bytes},
  c: Sigma<&2, &2, BelowTrace<x0, b>, t => {BelowTrace.m(x0, b, t) == BelowTrace.m(x1, b, t2) : XM.Bytes}>) ->
  BelowEq(x0, x2, b):
  (t, et) = c
  (t, Equal.trans(XM.Bytes, BelowTrace.m(x0, b, t), BelowTrace.m(x1, b, t2), x2, et, e2))

def below.trans(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +b: Word(64n),
  h1: BelowEq(x0, x1, b), h2: BelowEq(x1, x2, b)) -> BelowEq(x0, x2, b):
  (t1, e1) = h1
  (+t2, e2) = h2
  below.trans.go(x0, x1, x2, b, t2, e2, below_trace.cat(x0, x1, b, t1, e1, t2))

# Preservation lemmas from BelowEq
def stack_hi.ne_lt28672(+a: Word(64n), +hb: U32, hr: Iv.StackRange(a), hlt: {U32.is_lt(hb, 28672) == True{} : Bool}) ->
  {U32.is_eq(St.Hi(a), hb) == False{} : Bool}:
  (hge, _) = hr
  +hl = u32.ge.to_le(St.Hi(a), 28672, hge)
  Q.eq.sym(hb, St.Hi(a), False{}, Q.lt.ne(hb, St.Hi(a), Q.lt.le.trans(hb, 28672, St.Hi(a), hlt, hl)))

def stack_hi.ge256(+a: Word(64n), hr: Iv.StackRange(a)) -> {U32.is_le(256, St.Hi(a)) == True{} : Bool}:
  (hge, _) = hr
  Iv.cmp.trans.le(32n, H.bits(256), H.bits(28672), H.bits(St.Hi(a)), {==}, u32.ge.to_le(St.Hi(a), 28672, hge))

def below_trace.code_same(+x0: XM.Bytes, +m0: XM.Bytes, +b: Word(64n), cs0: St.CodeSame(x0, m0), t: BelowTrace<x0, b>) ->
  St.CodeSame(BelowTrace.m(x0, b, t), m0):
  match t:
    case BelowTrace.refl{}: cs0
    case BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      Iv.code_same.store64.aligned(BelowTrace.m(x0, b, prev), m0, addr, w,
        below_trace.code_same(x0, m0, b, cs0, prev), ha, stack_hi.ge256(addr, hr))

def below.code_same(+x0: XM.Bytes, +x1: XM.Bytes, +m0: XM.Bytes, +b: Word(64n),
  cs0: St.CodeSame(x0, m0), hb: BelowEq(x0, x1, b)) -> St.CodeSame(x1, m0):
  (+t, e) = hb
  %e : St.CodeSame(_, m0)
  below_trace.code_same(x0, m0, b, cs0, t)

def below_trace.mem_bytes(+x0: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +b: Word(64n),
  +hlt: {U32.is_lt(hi_base, 28672) == True{} : Bool}, mb0: St.MemBytes(x0, hi_base, wbytes), t: BelowTrace<x0, b>) ->
  St.MemBytes(BelowTrace.m(x0, b, t), hi_base, wbytes):
  match t:
    case BelowTrace.refl{}: mb0
    case BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      Iv.mem_bytes.store64.aligned_other(BelowTrace.m(x0, b, prev), hi_base, wbytes, addr, w,
        below_trace.mem_bytes(x0, hi_base, wbytes, b, hlt, mb0, prev), ha, stack_hi.ne_lt28672(addr, hi_base, hr, hlt))

def below.mem_bytes(+x0: XM.Bytes, +x1: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +b: Word(64n),
  +hlt: {U32.is_lt(hi_base, 28672) == True{} : Bool}, mb0: St.MemBytes(x0, hi_base, wbytes), hb: BelowEq(x0, x1, b)) ->
  St.MemBytes(x1, hi_base, wbytes):
  (+t, e) = hb
  %e : St.MemBytes(_, hi_base, wbytes)
  below_trace.mem_bytes(x0, hi_base, wbytes, b, hlt, mb0, t)

def below_trace.glob_rel(+x0: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +b: Word(64n), hg0: Iv.GlobRel(x0, gls, p0, p1, nf, argc), t: BelowTrace<x0, b>) ->
  Iv.GlobRel(BelowTrace.m(x0, b, t), gls, p0, p1, nf, argc):
  match t:
    case BelowTrace.refl{}: hg0
    case BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      Iv.glob_rel.store64.aligned_hi_ne(BelowTrace.m(x0, b, prev), gls, p0, p1, nf, argc, addr, w,
        below_trace.glob_rel(x0, gls, p0, p1, nf, argc, b, hg0, prev), ha, stack_hi.ne_lt28672(addr, 256, hr, {==}))

def below.glob_rel(+x0: XM.Bytes, +x1: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +b: Word(64n), hg0: Iv.GlobRel(x0, gls, p0, p1, nf, argc), hb: BelowEq(x0, x1, b)) ->
  Iv.GlobRel(x1, gls, p0, p1, nf, argc):
  (+t, e) = hb
  %e : Iv.GlobRel(_, gls, p0, p1, nf, argc)
  below_trace.glob_rel(x0, gls, p0, p1, nf, argc, b, hg0, t)

def u32.aligned8.add(a: U32, b: U32,
  ha: St.Aligned8(H.W64(256, a)), hb: St.Aligned8(H.W64(256, b))) ->
  St.Aligned8(H.W64(256, U32.add(a, b))):
  match a b:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, +ta}}}} U32{WCon{+b0, WCon{+b1, WCon{+b2, +tb}}}}:
      (ea0, (ea1, ea2)) = ha
      (eb0, (eb1, eb2)) = hb
      %Equal.sym(Bool, a0, False{}, ea0) : St.Aligned8(H.W64(256, U32.add(U32{WCon{_, WCon{a1, WCon{a2, ta}}}}, U32{WCon{b0, WCon{b1, WCon{b2, tb}}}})))
      %Equal.sym(Bool, a1, False{}, ea1) : St.Aligned8(H.W64(256, U32.add(U32{WCon{False{}, WCon{_, WCon{a2, ta}}}}, U32{WCon{b0, WCon{b1, WCon{b2, tb}}}})))
      %Equal.sym(Bool, a2, False{}, ea2) : St.Aligned8(H.W64(256, U32.add(U32{WCon{False{}, WCon{False{}, WCon{_, ta}}}}, U32{WCon{b0, WCon{b1, WCon{b2, tb}}}})))
      %Equal.sym(Bool, b0, False{}, eb0) : St.Aligned8(H.W64(256, U32.add(U32{WCon{False{}, WCon{False{}, WCon{False{}, ta}}}}, U32{WCon{_, WCon{b1, WCon{b2, tb}}}})))
      %Equal.sym(Bool, b1, False{}, eb1) : St.Aligned8(H.W64(256, U32.add(U32{WCon{False{}, WCon{False{}, WCon{False{}, ta}}}}, U32{WCon{False{}, WCon{_, WCon{b2, tb}}}})))
      %Equal.sym(Bool, b2, False{}, eb2) : St.Aligned8(H.W64(256, U32.add(U32{WCon{False{}, WCon{False{}, WCon{False{}, ta}}}}, U32{WCon{False{}, WCon{False{}, WCon{_, tb}}}})))
      ({==}, ({==}, {==}))

def u32.aligned8.shl1(x: U32, hx: St.Aligned8(H.W64(256, x))) -> St.Aligned8(H.W64(256, U32.shl(x))):
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +tx}}}}:
      (e0, (e1, _)) = hx
      %Equal.sym(Bool, b0, False{}, e0) : St.Aligned8(H.W64(256, U32.shl(U32{WCon{_, WCon{b1, WCon{b2, tx}}}})))
      %Equal.sym(Bool, b1, False{}, e1) : St.Aligned8(H.W64(256, U32.shl(U32{WCon{False{}, WCon{_, WCon{b2, tx}}}})))
      ({==}, ({==}, {==}))

def u32.aligned8.shl4(+i: U32) -> St.Aligned8(H.W64(256, U32.shln(i, 4n))):
  u32.aligned8.shl1(U32.shln(i, 3n), Iv.aligned8.of_shl3(256, i))

def fn_entry.store64.stack(+m1: XM.Bytes, +i: U32, +va: Word(64n), +ar: U32, +addr: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(addr), +hr: Iv.StackRange(addr), hf: Iv.FnEntry(m1, i, va, ar)) ->
  Iv.FnEntry(St.Bytes.store64(m1, addr, w), i, va, ar):
  (h1, h2) = hf
  +off = U32.shln(i, 4n)
  +hne = stack_hi.ne_lt28672(addr, 256, hr, {==})
  +a1 = H.W64(256, U32.add(1048576, off))
  +a2 = H.W64(256, U32.add(1048576, U32.add(off, 8)))
  +al_off = u32.aligned8.shl4(i)
  +al1: St.Aligned8(a1) = u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), al_off)
  +al2: St.Aligned8(a2) = u32.aligned8.add(1048576, U32.add(off, 8), ({==}, ({==}, {==})), u32.aligned8.add(off, 8, al_off, ({==}, ({==}, {==}))))
  +hn1: {U32.is_eq(St.Hi(addr), St.Hi(a1)) == False{} : Bool} =
    (%Equal.sym(U32, St.Hi(a1), 256, H.hi.of(256, U32.add(1048576, off))) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool}; hne)
  +hn2: {U32.is_eq(St.Hi(addr), St.Hi(a2)) == False{} : Bool} =
    (%Equal.sym(U32, St.Hi(a2), 256, H.hi.of(256, U32.add(1048576, U32.add(off, 8)))) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool}; hne)
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(m1, addr, w), a1), St.Bytes.load64(m1, a1), va, Iv.load64.store64.hi_ne(m1, addr, a1, w, ha, al1, hn1), h1),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(m1, addr, w), a2), St.Bytes.load64(m1, a2), H.W64(0, ar), Iv.load64.store64.hi_ne(m1, addr, a2, w, ha, al2, hn2), h2))

def below_trace.fn_entry(+x0: XM.Bytes, +i: U32, +va: Word(64n), +ar: U32, +b: Word(64n),
  hf0: Iv.FnEntry(x0, i, va, ar), t: BelowTrace<x0, b>) ->
  Iv.FnEntry(BelowTrace.m(x0, b, t), i, va, ar):
  match t:
    case BelowTrace.refl{}: hf0
    case BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      fn_entry.store64.stack(BelowTrace.m(x0, b, prev), i, va, ar, addr, w, ha, hr, below_trace.fn_entry(x0, i, va, ar, b, hf0, prev))

def below.fn_entry(+x0: XM.Bytes, +x1: XM.Bytes, +i: U32, +va: Word(64n), +ar: U32, +b: Word(64n),
  hf0: Iv.FnEntry(x0, i, va, ar), hb: BelowEq(x0, x1, b)) -> Iv.FnEntry(x1, i, va, ar):
  (+t, e) = hb
  %e : Iv.FnEntry(_, i, va, ar)
  below_trace.fn_entry(x0, i, va, ar, b, hf0, t)

def cmp.lt.ne_false(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ff({True{} == False{} : Bool}, h)
    case GT{}: K.ff({False{} == False{} : Bool}, h)

def u64.lt.ne_false(+a: Word(64n), +b: Word(64n), h: {XW.U64.lt_u(a, b) == True{} : Bool}) -> {XW.U64.eq(a, b) == False{} : Bool}:
  cmp.lt.ne_false(Word.cmp(64n, a, b), h)

def below_trace.load64_gt(+x0: XM.Bytes, +b: Word(64n), +c: Word(64n),
  +hc: St.Aligned8(c), +hgt: {XW.U64.lt_u(b, c) == True{} : Bool}, t: BelowTrace<x0, b>) ->
  {St.Bytes.load64(BelowTrace.m(x0, b, t), c) == St.Bytes.load64(x0, c) : Word(64n)}:
  match t:
    case BelowTrace.refl{}: {==}
    case BelowTrace.store{+addr, +w, ha, _, hle, +prev}:
      +hlt: {XW.U64.lt_u(addr, c) == True{} : Bool} = XMm.cmp.trans.le_lt(64n, addr, b, c, hle, hgt)
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(BelowTrace.m(x0, b, prev), addr, w), c),
        St.Bytes.load64(BelowTrace.m(x0, b, prev), c),
        St.Bytes.load64(x0, c),
        St.load64.store64.ne_aligned(BelowTrace.m(x0, b, prev), addr, c, w, ha, hc, u64.lt.ne_false(addr, c, hlt)),
        below_trace.load64_gt(x0, b, c, hc, hgt, prev))

def below.load64_gt(+x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +c: Word(64n),
  +hc: St.Aligned8(c), +hgt: {XW.U64.lt_u(b, c) == True{} : Bool}, hb: BelowEq(x0, x1, b)) ->
  {St.Bytes.load64(x1, c) == St.Bytes.load64(x0, c) : Word(64n)}:
  (+t, e) = hb
  %e : {St.Bytes.load64(_, c) == St.Bytes.load64(x0, c) : Word(64n)}
  below_trace.load64_gt(x0, b, c, hc, hgt, t)

# 2. StackRel & LocalsRel preservation + step.load_slot / step.store_slot / step.jne_rel8_2
# -----------------------------------------------------------------------------------------

def Ctx.m(ctx: Ob.Ctx) -> U32:
  match ctx:
    case Ob.Ctx{m, _}: m

def Ctx.sp(ctx: Ob.Ctx) -> U32:
  match ctx:
    case Ob.Ctx{_, sp}: sp

def LocalsFit(+i: U32, locs: List<&2, Sx.Wasm.Value>, +m: U32) -> Data:
  match locs:
    case Nil{}: Unit
    case Con{_, rest}:
      K.P2({U32.is_lt(i, m) == True{} : Bool}, LocalsFit(U32.inc(i), rest, m))

def below.locals_rel(+x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +m: U32, locs: List<&2, Sx.Wasm.Value>, +i: U32,
  +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  hf: LocalsFit(i, locs, m), hl: Iv.LocalsRel(x0, rbp, i, locs), +hb: BelowEq(x0, x1, Iv.SlotAddr(rbp, U32.inc(m)))) ->
  Iv.LocalsRel(x1, rbp, i, locs):
  match locs:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (h_lt, hf_r) = hf
      (hl0, hl_r) = hl
      +hgt = slot_addr.lt_of_gt(rbp, Ob.Local.slot(i), U32.inc(m), hhi, XMm.u32.lt.inc_lt(i, m, h_lt, hm_nc))
      (Equal.trans(Word(64n), St.Bytes.load64(x1, Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Bytes.load64(x0, Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Val64(v),
         below.load64_gt(x0, x1, Iv.SlotAddr(rbp, U32.inc(m)), Iv.SlotAddr(rbp, Ob.Local.slot(i)), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), ha), hgt, hb), hl0),
       below.locals_rel(x0, x1, rbp, m, rest, U32.inc(i), ha, hhi, hm_nc, hf_r, hl_r, hb))

# StackRel preservation under register writes (non-slot or slot >= len(stk)) & BelowEq
def slot_val.set_rip(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +rip: Word(64n)) ->
  {Iv.SlotVal(XE.Regs.set_rip(rs, rip), xbytes, rbp, ctx, d) == Iv.SlotVal(rs, xbytes, rbp, ctx, d) : Word(64n)}:
  Equal.cong(Word(64n), Word(64n), z => Bool.pick(Word(64n), U32.is_lt(d, 8), z, St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))),
    XE.Regs.get(XE.Regs.set_rip(rs, rip), Ob.Slot.reg(d)), XE.Regs.get(rs, Ob.Slot.reg(d)), St.regs.get.set_rip(rs, Ob.Slot.reg(d), rip))

def slot_val.set_flags(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +fl: XW.Flags) ->
  {Iv.SlotVal(XE.Regs.set_flags(rs, fl), xbytes, rbp, ctx, d) == Iv.SlotVal(rs, xbytes, rbp, ctx, d) : Word(64n)}:
  Equal.cong(Word(64n), Word(64n), z => Bool.pick(Word(64n), U32.is_lt(d, 8), z, St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))),
    XE.Regs.get(XE.Regs.set_flags(rs, fl), Ob.Slot.reg(d)), XE.Regs.get(rs, Ob.Slot.reg(d)), St.regs.get.set_flags(rs, Ob.Slot.reg(d), fl))

def slot_val.set_reserved.if(lt8: Bool, +rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +r: U32, +v: Word(64n),
  +hlt: {U32.is_lt(d, 8) == lt8 : Bool}, +hr16: {U32.is_lt(r, 16) == True{} : Bool}, +hres: {St.IsReserved(r) == True{} : Bool}) ->
  {Iv.SlotVal(XE.Regs.set(rs, r, v), xbytes, rbp, ctx, d) == Iv.SlotVal(rs, xbytes, rbp, ctx, d) : Word(64n)}:
  match lt8:
    case False{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(rs, r, v), Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case True{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(rs, r, v), Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      St.regs.get.set.ne(rs, r, Ob.Slot.reg(d), v, hr16, St.slot_reg.lt16(d, hlt), Mc.u32.eq.sym(Ob.Slot.reg(d), r, St.slot_reg.ne_reserved(d, r, hlt, hres)))

def slot_val.set_reserved(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +r: U32, +v: Word(64n),
  hr16: {U32.is_lt(r, 16) == True{} : Bool}, hres: {St.IsReserved(r) == True{} : Bool}) ->
  {Iv.SlotVal(XE.Regs.set(rs, r, v), xbytes, rbp, ctx, d) == Iv.SlotVal(rs, xbytes, rbp, ctx, d) : Word(64n)}:
  slot_val.set_reserved.if(U32.is_lt(d, 8), rs, xbytes, rbp, ctx, d, r, v, {==}, hr16, hres)

def stack_rel.set_rip(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>, +rip: Word(64n),
  hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) -> Iv.StackRel(XE.Regs.set_rip(rs, rip), xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (h0, hr) = hs
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set_rip(rs, rip), xbytes, rbp, ctx, d), Iv.SlotVal(rs, xbytes, rbp, ctx, d), St.Val64(v),
         slot_val.set_rip(rs, xbytes, rbp, ctx, d, rip), h0),
       stack_rel.set_rip(rs, xbytes, rbp, ctx, rest, rip, hr))

def stack_rel.set_flags(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>, +fl: XW.Flags,
  hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) -> Iv.StackRel(XE.Regs.set_flags(rs, fl), xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (h0, hr) = hs
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set_flags(rs, fl), xbytes, rbp, ctx, d), Iv.SlotVal(rs, xbytes, rbp, ctx, d), St.Val64(v),
         slot_val.set_flags(rs, xbytes, rbp, ctx, d, fl), h0),
       stack_rel.set_flags(rs, xbytes, rbp, ctx, rest, fl, hr))

def stack_rel.set_reserved(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>, +r: U32, +v: Word(64n),
  +hr16: {U32.is_lt(r, 16) == True{} : Bool}, +hres: {St.IsReserved(r) == True{} : Bool},
  hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) -> Iv.StackRel(XE.Regs.set(rs, r, v), xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+val, +rest}:
      (h0, hr) = hs
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set(rs, r, v), xbytes, rbp, ctx, d), Iv.SlotVal(rs, xbytes, rbp, ctx, d), St.Val64(val),
         slot_val.set_reserved(rs, xbytes, rbp, ctx, d, r, v, hr16, hres), h0),
       stack_rel.set_reserved(rs, xbytes, rbp, ctx, rest, r, v, hr16, hres, hr))

# StackRel preservation when setting any slot reg >= len(stk)
def slot_val.set_reg_ne.if(lt8: Bool, +rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +r: U32, +v: Word(64n),
  +hlt: {U32.is_lt(d, 8) == lt8 : Bool}, +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  hne: {U32.is_lt(d, 8) == True{} : Bool} -> {U32.is_eq(r, Ob.Slot.reg(d)) == False{} : Bool}) ->
  {Iv.SlotVal(XE.Regs.set(rs, r, v), xbytes, rbp, ctx, d) == Iv.SlotVal(rs, xbytes, rbp, ctx, d) : Word(64n)}:
  match lt8:
    case False{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(rs, r, v), Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case True{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(rs, r, v), Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      St.regs.get.set.ne(rs, r, Ob.Slot.reg(d), v, hr16, St.slot_reg.lt16(d, hlt), hne(hlt))

def u32.from_nat.lt(+a: Nat, +b: Nat, +hlt: {Nat.is_lt(a, b) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == True{} : Bool}:
  +ha = N.fits.le(32n, a, b, K.lt.weak(a, b, hlt), hb)
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.is_lt(_, U32.from_nat(b)) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.is_lt(U32{N.from(32n, a)}, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, a), N.from(32n, b)), Nat.cmp(a, b), Q.cmp(32n, a, b, ha, hb)) : {Cmp.is_lt(_) == True{} : Bool}
  hlt

def nat.le_succ.lt(d: Nat, a: Nat, h: {Nat.is_le(1n+d, a) == True{} : Bool}) -> {Nat.is_lt(d, a) == True{} : Bool}:
  match d a:
    case _ 0n: K.ff({Nat.is_lt(d, 0n) == True{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+p 1n+q: nat.le_succ.lt(p, q, h)

def stack_rel.set_slot_ge(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>,
  +a: Nat, +v: Word(64n), +ha8: {U32.is_lt(U32.from_nat(a), 8) == True{} : Bool},
  +hle: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), a) == True{} : Bool},
  +haf: {N.fits(32n, a) == True{} : Bool},
  hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) ->
  Iv.StackRel(XE.Regs.set(rs, Ob.Slot.reg(U32.from_nat(a)), v), xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+val, +rest}:
      (h0, hr) = hs
      +d_n = List.length(&2, Sx.Wasm.Value, rest)
      +d = U32.from_nat(d_n)
      +hd_lt_a: {Nat.is_lt(d_n, a) == True{} : Bool} = nat.le_succ.lt(d_n, a, hle)
      +h_lt_a: {U32.is_lt(d, U32.from_nat(a)) == True{} : Bool} = u32.from_nat.lt(d_n, a, hd_lt_a, haf)
      (Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set(rs, Ob.Slot.reg(U32.from_nat(a)), v), xbytes, rbp, ctx, d), Iv.SlotVal(rs, xbytes, rbp, ctx, d), St.Val64(val),
         slot_val.set_reg_ne.if(U32.is_lt(d, 8), rs, xbytes, rbp, ctx, d, Ob.Slot.reg(U32.from_nat(a)), v, {==}, St.slot_reg.lt16(U32.from_nat(a), ha8),
           hd8 => Mc.u32.eq.sym(Ob.Slot.reg(d), Ob.Slot.reg(U32.from_nat(a)), St.slot_reg.inj(d, U32.from_nat(a), hd8, ha8, Q.lt.ne(d, U32.from_nat(a), h_lt_a)))), h0),
       stack_rel.set_slot_ge(rs, xbytes, rbp, ctx, rest, a, v, ha8, K.lt.weak(d_n, a, hd_lt_a), haf, hr))

# Data-typed StackRel preservation under BelowEq
def AboveSpill(+b: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>) -> Data:
  match stk:
    case Nil{}: Unit
    case Con{_, rest}:
      K.P2(Bool.pick(Data, U32.is_lt(U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), 8), Unit,
             {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))))) == True{} : Bool}),
           AboveSpill(b, rbp, ctx, rest))

def slot_val.below.if(lt8: Bool, +rs: XE.Regs, +x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +b: Word(64n),
  +hlt: {U32.is_lt(d, 8) == lt8 : Bool}, +ha: St.Aligned8(rbp),
  hgt: Bool.pick(Data, U32.is_lt(d, 8), Unit, {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool}),
  hb: BelowEq(x0, x1, b)) ->
  {Iv.SlotVal(rs, x1, rbp, ctx, d) == Iv.SlotVal(rs, x0, rbp, ctx, d) : Word(64n)}:
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case False{}:
      +hg: {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool} =
        (%hlt : Bool.pick(Data, _, Unit, {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool}); hgt)
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      below.load64_gt(x0, x1, b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)), Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, d), ha), hg, hb)

def stack_rel.below(+rs: XE.Regs, +x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>, +b: Word(64n),
  +ha: St.Aligned8(rbp), hgt: AboveSpill(b, rbp, ctx, stk), +hb: BelowEq(x0, x1, b),
  hs: Iv.StackRel(rs, x0, rbp, ctx, stk)) -> Iv.StackRel(rs, x1, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+val, +rest}:
      (hg0, hgr) = hgt
      (h0, hr) = hs
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs, x1, rbp, ctx, d), Iv.SlotVal(rs, x0, rbp, ctx, d), St.Val64(val),
         slot_val.below.if(U32.is_lt(d, 8), rs, x0, x1, rbp, ctx, d, b, {==}, ha, hg0, hb), h0),
       stack_rel.below(rs, x0, x1, rbp, ctx, rest, b, ha, hgr, hb, hr))

# Length of pure.bs helpers for rip tracking
def list.len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)), Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), list.len.app(A, rest, ys))

def list.len.kapp(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, K.app(A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  list.len.app(A, xs, ys)

def code_span.app(+bs: Bs(), +bs1: Bs(), +bs2: Bs(), +eq: {bs == K.app(Word(8n), bs1, bs2) : Bs()},
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  +hc: Mc.CodeSpan(bs, bss, lo, hi, m0, rip)) ->
  K.P2(Mc.CodeSpan(bs1, bss, lo, hi, m0, rip),
       Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), bs1))))):
  +hc_app: Mc.CodeSpan(K.app(Word(8n), bs1, bs2), bss, lo, hi, m0, rip) =
    (%eq : Mc.CodeSpan(_, bss, lo, hi, m0, rip); hc)
  Mc.code_span.split_k(bs1, bs2, bss, lo, hi, m0, rip, hc_app)

# Exact pure.bs lengths of our micro-primitives (so step.* ends at rip + len(pure.bs))
def Mov64.len(+dst: U32, +src: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(dst, src), 0n, 3n)

def len.mov64.if(eq: Bool, +dst: U32, +src: U32, +heq: {U32.is_eq(dst, src) == eq : Bool}) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov64(dst, src, o), Xe.pure.mov64(dst, src))) == Mov64.len(dst, src) : Nat}:
  match eq:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(dst, src), True{}, heq) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), Xe.pure.id(), Xe.pure.rr64(137, dst, src)))) == Bool.pick(Nat, _, 0n, 3n) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(dst, src), False{}, heq) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), Xe.pure.id(), Xe.pure.rr64(137, dst, src)))) == Bool.pick(Nat, _, 0n, 3n) : Nat}
      {==}

def len.mov64(+dst: U32, +src: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov64(dst, src, o), Xe.pure.mov64(dst, src))) == Mov64.len(dst, src) : Nat}:
  len.mov64.if(U32.is_eq(dst, src), dst, src, {==})

def len.rex_opt.if(eq: Bool, +r: U32, +x: U32, +b: U32, +heq: {U32.is_eq(Ob.Rex(0, r, x, b), 64) == eq : Bool}) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(r, x, b, o), Xe.pure.rex_opt(r, x, b))) == Dc.Rex.opt.len(r, x, b) : Nat}:
  match eq:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(Ob.Rex(0, r, x, b), 64), True{}, heq) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Out.byte(Ob.Rex(0, r, x, b), o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.Out.byte(Ob.Rex(0, r, x, b), o1), Xe.pure.id(), Xe.pure.byte(Ob.Rex(0, r, x, b))))) == Bool.pick(Nat, _, 0n, 1n) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(Ob.Rex(0, r, x, b), 64), False{}, heq) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Out.byte(Ob.Rex(0, r, x, b), o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.Out.byte(Ob.Rex(0, r, x, b), o1), Xe.pure.id(), Xe.pure.byte(Ob.Rex(0, r, x, b))))) == Bool.pick(Nat, _, 0n, 1n) : Nat}
      {==}

def len.rex_opt(+r: U32, +x: U32, +b: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(r, x, b, o), Xe.pure.rex_opt(r, x, b))) == Dc.Rex.opt.len(r, x, b) : Nat}:
  len.rex_opt.if(U32.is_eq(Ob.Rex(0, r, x, b), 64), r, x, b, {==})

def len.rr32(+op: U32, +dst: U32, +src: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src))) ==
   Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n) : Nat}:
  +e0 = Xe.pure.bs.then(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), Ob.Out.byte(op, o)),
    Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)),
    Xe.pure.then(o => Ob.Out.byte(op, o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), o), Xe.pure.byte(op), Xe.pure.byte(Ob.ModRM(3, src, dst))))
  Equal.trans(Nat,
    List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src))),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(op), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))])),
    Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
      Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(op), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))]), e0),
    Equal.trans(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(op), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))])),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)))), 2n),
      Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n),
      list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(op), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))]),
      Equal.cong(Nat, Nat, z => Nat.add(z, 2n), List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)))),
        Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), len.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)))))

def len.imul32(+dst: U32, +src: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src))) ==
   Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n) : Nat}:
  +e0 = Xe.pure.bs.then(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, Ob.Out.byte(15, o))),
    Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)),
    Xe.pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, o)),
      Xe.pure.byte(15), Xe.pure.then(o => Ob.Out.byte(175, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), Xe.pure.byte(175), Xe.pure.byte(Ob.ModRM(3, dst, src)))))
  Equal.trans(Nat,
    List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src))),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))])),
    Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
      Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))]), e0),
    Equal.trans(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))])),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)))), 3n),
      Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n),
      list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))]),
      Equal.cong(Nat, Nat, z => Nat.add(z, 3n), List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o), Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)))),
        Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), len.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)))))

def len.shift32(+ext: U32, +dst: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst))) ==
   Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n) : Nat}:
  +e0 = Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), o => Ob.Out.byte(Ob.ModRM(3, ext, dst), Ob.Out.byte(211, o)),
    Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
    Xe.pure.then(o => Ob.Out.byte(211, o), o => Ob.Out.byte(Ob.ModRM(3, ext, dst), o), Xe.pure.byte(211), Xe.pure.byte(Ob.ModRM(3, ext, dst))))
  Equal.trans(Nat,
    List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst))),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(211), Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))])),
    Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
      Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(211), Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))]), e0),
    Equal.trans(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(211), Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))])),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))), 2n),
      Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n),
      list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), [Sd.Byte.from_u32(211), Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))]),
      Equal.cong(Nat, Nat, z => Nat.add(z, 2n), List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))),
        Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), len.rex_opt(0, 0, Ob.Reg.hi(dst)))))

def len.push(+r: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r))) ==
   Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n) : Nat}:
  +e0 = Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(80, Ob.Reg.lo(r)), o),
    Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)), Xe.pure.byte(U32.add(80, Ob.Reg.lo(r))))
  Equal.trans(Nat,
    List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r))),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(80, Ob.Reg.lo(r)))])),
    Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
      Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(80, Ob.Reg.lo(r)))]), e0),
    Equal.trans(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(80, Ob.Reg.lo(r)))])),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)))), 1n),
      Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n),
      list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(80, Ob.Reg.lo(r)))]),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)))),
        Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), len.rex_opt(0, 0, Ob.Reg.hi(r)))))

def len.pop(+r: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r))) ==
   Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n) : Nat}:
  +e0 = Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(88, Ob.Reg.lo(r)), o),
    Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)), Xe.pure.byte(U32.add(88, Ob.Reg.lo(r))))
  Equal.trans(Nat,
    List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r))),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(88, Ob.Reg.lo(r)))])),
    Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n),
    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
      Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(88, Ob.Reg.lo(r)))]), e0),
    Equal.trans(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(88, Ob.Reg.lo(r)))])),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)))), 1n),
      Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n),
      list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r))), [Sd.Byte.from_u32(U32.add(88, Ob.Reg.lo(r)))]),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)))),
        Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), len.rex_opt(0, 0, Ob.Reg.hi(r)))))

def len.load_rbp.if(sh: Bool, +dst: U32, +slot: U32, +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot))) == Mc.LoadRbp.len(slot) : Nat}:
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), Xe.pure.load_base(dst, 5, Ob.Neg8.lo(slot)), Xe.pure.load_rbp_far(dst, slot)))) == Bool.pick(Nat, _, 7n, 15n) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), Xe.pure.load_base(dst, 5, Ob.Neg8.lo(slot)), Xe.pure.load_rbp_far(dst, slot)))) == Bool.pick(Nat, _, 7n, 15n) : Nat}
      {==}

def len.load_rbp(+dst: U32, +slot: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot))) == Mc.LoadRbp.len(slot) : Nat}:
  len.load_rbp.if(U32.is_lt(slot, 268435456), dst, slot, {==})

def len.store_rbp.if(sh: Bool, +src: U32, +slot: U32, +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot))) == Mc.LoadRbp.len(slot) : Nat}:
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot, o1), Xe.pure.store_base(5, Ob.Neg8.lo(slot), src), Xe.pure.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot)))) == Bool.pick(Nat, _, 7n, 15n) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot, o1), Xe.pure.store_base(5, Ob.Neg8.lo(slot), src), Xe.pure.store_rbp_far(src, Mc.StoreRbp.tmp(src), slot)))) == Bool.pick(Nat, _, 7n, 15n) : Nat}
      {==}

def len.store_rbp(+src: U32, +slot: U32) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot))) == Mc.LoadRbp.len(slot) : Nat}:
  len.store_rbp.if(U32.is_lt(slot, 268435456), src, slot, {==})

# Register algebra helpers for load_slot / store_slot

def regs.set.same(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v1: Word(64n), +v2: Word(64n)) ->
  {XE.Regs.set(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v1), Dc.Reg4(b0, b1, b2, b3), v2) == XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v2) : XE.Regs}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.set_rip.set.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v: Word(64n), +rip: Word(64n)) ->
  {XE.Regs.set_rip(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v), rip) == XE.Regs.set(XE.Regs.set_rip(rs, rip), Dc.Reg4(b0, b1, b2, b3), v) : XE.Regs}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.set.get.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool) ->
  {XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), XE.Regs.get(rs, Dc.Reg4(b0, b1, b2, b3))) == rs : XE.Regs}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.set_rip.self(rs: XE.Regs) -> {XE.Regs.set_rip(rs, XE.Regs.rip(rs)) == rs : XE.Regs}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def regs.set.overwrite(+rs: XE.Regs, +r: U32, +v1: Word(64n), +v2: Word(64n), hr: {U32.is_lt(r, 16) == True{} : Bool}) ->
  {XE.Regs.set(XE.Regs.set(rs, r, v1), r, v2) == XE.Regs.set(rs, r, v2) : XE.Regs}:
  Dc.reg.elim(u => {XE.Regs.set(XE.Regs.set(rs, u, v1), u, v2) == XE.Regs.set(rs, u, v2) : XE.Regs}, r, hr,
    b0 => b1 => b2 => b3 => regs.set.same(rs, b0, b1, b2, b3, v1, v2))

def regs.set_rip.set(+rs: XE.Regs, +r: U32, +v: Word(64n), +rip: Word(64n), hr: {U32.is_lt(r, 16) == True{} : Bool}) ->
  {XE.Regs.set_rip(XE.Regs.set(rs, r, v), rip) == XE.Regs.set(XE.Regs.set_rip(rs, rip), r, v) : XE.Regs}:
  Dc.reg.elim(u => {XE.Regs.set_rip(XE.Regs.set(rs, u, v), rip) == XE.Regs.set(XE.Regs.set_rip(rs, rip), u, v) : XE.Regs}, r, hr,
    b0 => b1 => b2 => b3 => regs.set_rip.set.go(rs, b0, b1, b2, b3, v, rip))

def regs.set.get(+rs: XE.Regs, +r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool}) ->
  {XE.Regs.set(rs, r, XE.Regs.get(rs, r)) == rs : XE.Regs}:
  Dc.reg.elim(u => {XE.Regs.set(rs, u, XE.Regs.get(rs, u)) == rs : XE.Regs}, r, hr,
    b0 => b1 => b2 => b3 => regs.set.get.go(rs, b0, b1, b2, b3))

def load_rbp.regs.eq.if(sh: Bool, +rs: XE.Regs, +xbytes: XM.Bytes, +dst: U32, +slot: U32,
  +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}, +hd: {U32.is_lt(dst, 16) == True{} : Bool}) ->
  {Mc.LoadRbp.regs(rs, xbytes, dst, slot) ==
   XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Mc.LoadRbp.len(slot)))), dst,
     St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))) : XE.Regs}:
  match sh:
    case True{}:
      +val = St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))
      +rip = XE.Regs.rip(rs)
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        {Bool.pick(XE.Regs, _, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n))), dst, val),
           XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))), dst, val)) ==
         XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Bool.pick(Nat, _, 7n, 15n)))), dst, val) : XE.Regs}
      {==}
    case False{}:
      +val = St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))
      +rip = XE.Regs.rip(rs)
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        {Bool.pick(XE.Regs, _, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n))), dst, val),
           XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))), dst, val)) ==
         XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Bool.pick(Nat, _, 7n, 15n)))), dst, val) : XE.Regs}
      +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(10n)))
      +e1: {XE.Regs.set_rip(XE.Regs.set(rs1, dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))) ==
            XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot)) : XE.Regs} =
        Equal.trans(XE.Regs,
          XE.Regs.set_rip(XE.Regs.set(rs1, dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))),
          XE.Regs.set(XE.Regs.set_rip(rs1, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot)),
          XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot)),
          regs.set_rip.set(rs1, dst, Iv.Neg8(slot), Word.add(64n, rip, XW.U64.from_nat(15n)), hd),
          Equal.cong(XE.Regs, XE.Regs, z => XE.Regs.set(z, dst, Iv.Neg8(slot)),
            XE.Regs.set_rip(rs1, Word.add(64n, rip, XW.U64.from_nat(15n))),
            XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))),
            Mc.regs.set_rip.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(10n)), Word.add(64n, rip, XW.U64.from_nat(15n)))))
      Equal.trans(XE.Regs,
        XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(rs1, dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))), dst, val),
        XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot)), dst, val),
        XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, val),
        Equal.cong(XE.Regs, XE.Regs, z => XE.Regs.set(z, dst, val),
          XE.Regs.set_rip(XE.Regs.set(rs1, dst, Iv.Neg8(slot)), Word.add(64n, rip, XW.U64.from_nat(15n))),
          XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot)), e1),
        regs.set.overwrite(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(15n))), dst, Iv.Neg8(slot), val, hd))

def mov64.regs.eq.if(eq: Bool, +rs: XE.Regs, +dst: U32, +src: U32, +heq: {U32.is_eq(dst, src) == eq : Bool},
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}) ->
  {Mc.Mov64.regs(rs, dst, src) ==
   XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Mov64.len(dst, src)))), dst, XE.Regs.get(rs, src)) : XE.Regs}:
  match eq:
    case True{}:
      +eds: {dst == src : U32} = Q.eq.of(dst, src, heq)
      %Equal.sym(Bool, U32.is_eq(dst, src), True{}, heq) :
        {Bool.pick(XE.Regs, _, rs, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src))) ==
         XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, 0n, 3n)))), dst, XE.Regs.get(rs, src)) : XE.Regs}
      %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), W.adc.zero(64n, XE.Regs.rip(rs))) :
        {rs == XE.Regs.set(XE.Regs.set_rip(rs, _), dst, XE.Regs.get(rs, src)) : XE.Regs}
      %Equal.sym(XE.Regs, XE.Regs.set_rip(rs, XE.Regs.rip(rs)), rs, regs.set_rip.self(rs)) :
        {rs == XE.Regs.set(_, dst, XE.Regs.get(rs, src)) : XE.Regs}
      %eds : {rs == XE.Regs.set(rs, dst, XE.Regs.get(rs, _)) : XE.Regs}
      Equal.sym(XE.Regs, XE.Regs.set(rs, dst, XE.Regs.get(rs, dst)), rs, regs.set.get(rs, dst, hd))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(dst, src), False{}, heq) :
        {Bool.pick(XE.Regs, _, rs, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src))) ==
         XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, 0n, 3n)))), dst, XE.Regs.get(rs, src)) : XE.Regs}
      {==}

def mov64.steps.le2.go(b: Bool) -> {Nat.is_le(Bool.pick(Nat, b, 0n, 1n), 2n) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def load_rbp.steps.le2.go(b: Bool) -> {Nat.is_le(Bool.pick(Nat, b, 1n, 2n), 2n) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Clean step.load_slot: ALWAYS results in EXACTLY XE.Regs.set(XE.Regs.set_rip(rs, rip + len(bs)), dst, SlotVal(...))!
def step.load_slot.if(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +dst: U32, +hlt: {U32.is_lt(d, 8) == lt8 : Bool},
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}, hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hhi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool},
  hle: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, Nat, k =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
        Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
          dst, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, d)), xbytes, bits)))>:
  match lt8:
    case True{}:
      +rip = XE.Regs.rip(rs)
      +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(dst, Ob.Slot.reg(d), o), Xe.pure.mov64(dst, Ob.Slot.reg(d))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip) =
        (%hlt : Mc.CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1), o),
           Xe.pure.if(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1), Xe.pure.mov64(dst, Ob.Slot.reg(d)), Xe.pure.load_rbp(dst, Ob.Spill.slot(ctx, d)))),
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip); hc)
      +st = Mc.step.mov64(e, rs, xbytes, bits, dst, Ob.Slot.reg(d), hd, St.slot_reg.lt16(d, hlt), cs, hc1)
      +er = mov64.regs.eq.if(U32.is_eq(dst, Ob.Slot.reg(d)), rs, dst, Ob.Slot.reg(d), {==}, hd)
      +el = len.mov64(dst, Ob.Slot.reg(d))
      +hk: {Nat.is_le(Mc.Mov64.steps(dst, Ob.Slot.reg(d)), 2n) == True{} : Bool} =
        mov64.steps.le2.go(U32.is_eq(dst, Ob.Slot.reg(d)))
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
        Sigma<&2, &2, Nat, k =>
          K.P2({Nat.is_le(k, 2n) == True{} : Bool},
            XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
              Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n),
                Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1), o),
                  Xe.pure.if(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1), Xe.pure.mov64(dst, Ob.Slot.reg(d)), Xe.pure.load_rbp(dst, Ob.Spill.slot(ctx, d)))))))),
                dst, Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, d))))), xbytes, bits)))>
      (Mc.Mov64.steps(dst, Ob.Slot.reg(d)), (hk,
        (%Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov64(dst, Ob.Slot.reg(d), o), Xe.pure.mov64(dst, Ob.Slot.reg(d)))), Mov64.len(dst, Ob.Slot.reg(d)), el) :
           XSt.Steps(Mc.Mov64.steps(dst, Ob.Slot.reg(d)), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(_))), dst, XE.Regs.get(rs, Ob.Slot.reg(d))), xbytes, bits));
         %er : XSt.Steps(Mc.Mov64.steps(dst, Ob.Slot.reg(d)), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, _, xbytes, bits)); st)))
    case False{}:
      +rip = XE.Regs.rip(rs)
      +slot = Ob.Spill.slot(ctx, d)
      +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip) =
        (%hlt : Mc.CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, slot, o1), Xe.pure.mov64(dst, Ob.Slot.reg(d)), Xe.pure.load_rbp(dst, slot))),
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip); hc)
      +hcan = vmas.can.stack(e, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 8, True{}, False{}, slot_addr.stack_range(XE.Regs.get(rs, 5), slot, hhi, hle), {==})
      +st = Mc.step.load_rbp(e, rs, xbytes, bits, dst, slot, hd, hne4, hne5, hcan, cs, hc1)
      +er = load_rbp.regs.eq.if(U32.is_lt(slot, 268435456), rs, xbytes, dst, slot, {==}, hd)
      +el = len.load_rbp(dst, slot)
      +hk: {Nat.is_le(Mc.LoadRbp.steps(slot), 2n) == True{} : Bool} =
        load_rbp.steps.le2.go(U32.is_lt(slot, 268435456))
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
        Sigma<&2, &2, Nat, k =>
          K.P2({Nat.is_le(k, 2n) == True{} : Bool},
            XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
              Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n),
                Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, slot, o1), o),
                  Xe.pure.if(_, o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, slot, o1), Xe.pure.mov64(dst, Ob.Slot.reg(d)), Xe.pure.load_rbp(dst, slot))))))),
                dst, Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot)))), xbytes, bits)))>
      (Mc.LoadRbp.steps(slot), (hk,
        (%Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot))), Mc.LoadRbp.len(slot), el) :
           XSt.Steps(Mc.LoadRbp.steps(slot), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(_))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))), xbytes, bits));
         %er : XSt.Steps(Mc.LoadRbp.steps(slot), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, _, xbytes, bits)); st)))

def step.load_slot(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +dst: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}, hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hhi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool},
  hle: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, Nat, k =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
        Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
          dst, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, d)), xbytes, bits)))>:
  step.load_slot.if(U32.is_lt(d, 8), e, rs, xbytes, bits, ctx, d, dst, {==}, hd, hne4, hne5, hhi, hle, cs, hc)

# Clean step.store_slot helpers
def store_rbp.tmp.lt16.go(b: Bool) -> {U32.is_lt(Ob.If.u32(b, u => 3, u => 11), 16) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def store_rbp.tmp.lt16(+src: U32) -> {U32.is_lt(Mc.StoreRbp.tmp(src), 16) == True{} : Bool}:
  store_rbp.tmp.lt16.go(U32.is_eq(src, 11))

def store_rbp.tmp.res.go(b: Bool) -> {St.IsReserved(Ob.If.u32(b, u => 3, u => 11)) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def store_rbp.tmp.res(+src: U32) -> {St.IsReserved(Mc.StoreRbp.tmp(src)) == True{} : Bool}:
  store_rbp.tmp.res.go(U32.is_eq(src, 11))

def pinned.set_scratch(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +r: U32, +v: Word(64n),
  hp: Iv.PinnedRegs(rs, rsp, rbp), h11or3: Either<&2, &2, {r == 3 : U32}, {r == 11 : U32}>) ->
  Iv.PinnedRegs(XE.Regs.set(rs, r, v), rsp, rbp):
  match h11or3:
    case Inl{e}:
      %Equal.sym(U32, r, 3, e) : Iv.PinnedRegs(XE.Regs.set(rs, _, v), rsp, rbp)
      Iv.pinned.set_reg_other(rs, rsp, rbp, 3, v, hp, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Inr{e}:
      %Equal.sym(U32, r, 11, e) : Iv.PinnedRegs(XE.Regs.set(rs, _, v), rsp, rbp)
      Iv.pinned.set_reg_other(rs, rsp, rbp, 11, v, hp, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def store_rbp.tmp.scratch.go(b: Bool) -> Either<&2, &2, {Ob.If.u32(b, u => 3, u => 11) == 3 : U32}, {Ob.If.u32(b, u => 3, u => 11) == 11 : U32}>:
  match b:
    case True{}: Inl{{==}}
    case False{}: Inr{{==}}

def store_rbp.tmp.scratch(+src: U32) -> Either<&2, &2, {Mc.StoreRbp.tmp(src) == 3 : U32}, {Mc.StoreRbp.tmp(src) == 11 : U32}>:
  store_rbp.tmp.scratch.go(U32.is_eq(src, 11))

def store_rbp.regs.pinned.go(sh: Bool, +rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +src: U32, +slot: U32,
  +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}, hp: Iv.PinnedRegs(rs, rsp, rbp)) -> Iv.PinnedRegs(Mc.StoreRbp.regs(rs, src, slot), rsp, rbp):
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        Iv.PinnedRegs(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))), rsp, rbp)
      Iv.pinned.set_rip(rs, rsp, rbp, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)), hp)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        Iv.PinnedRegs(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))), rsp, rbp)
      Iv.pinned.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
        rsp, rbp, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)),
        pinned.set_scratch(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), rsp, rbp, Mc.StoreRbp.tmp(src), Iv.Neg8(slot),
          Iv.pinned.set_rip(rs, rsp, rbp, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n)), hp), store_rbp.tmp.scratch(src)))

def store_rbp.regs.pinned(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +src: U32, +slot: U32,
  hp: Iv.PinnedRegs(rs, rsp, rbp)) -> Iv.PinnedRegs(Mc.StoreRbp.regs(rs, src, slot), rsp, rbp):
  store_rbp.regs.pinned.go(U32.is_lt(slot, 268435456), rs, rsp, rbp, src, slot, {==}, hp)

def store_rbp.regs.rip.go(sh: Bool, +rs: XE.Regs, +src: U32, +slot: U32, +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}) ->
  {XE.Regs.rip(Mc.StoreRbp.regs(rs, src, slot)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Mc.LoadRbp.len(slot))) : Word(64n)}:
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        {XE.Regs.rip(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))))) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, 7n, 15n))) : Word(64n)}
      Mc.regs.rip.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)))
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        {XE.Regs.rip(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))))) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, 7n, 15n))) : Word(64n)}
      Mc.regs.rip.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
        Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))

def store_rbp.regs.rip(+rs: XE.Regs, +src: U32, +slot: U32) ->
  {XE.Regs.rip(Mc.StoreRbp.regs(rs, src, slot)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Mc.LoadRbp.len(slot))) : Word(64n)}:
  store_rbp.regs.rip.go(U32.is_lt(slot, 268435456), rs, src, slot, {==})

def store_rbp.regs.stack_rel.go(sh: Bool, +rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +src: U32, +slot: U32,
  +hsh: {U32.is_lt(slot, 268435456) == sh : Bool}, +stk: List<&2, Sx.Wasm.Value>, hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) ->
  Iv.StackRel(Mc.StoreRbp.regs(rs, src, slot), xbytes, rbp, ctx, stk):
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        Iv.StackRel(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))), xbytes, rbp, ctx, stk)
      stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)), hs)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        Iv.StackRel(Bool.pick(XE.Regs, _, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
          XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))), xbytes, rbp, ctx, stk)
      stack_rel.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Mc.StoreRbp.tmp(src), Iv.Neg8(slot)),
        xbytes, rbp, ctx, stk, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)),
        stack_rel.set_reserved(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), xbytes, rbp, ctx, stk,
          Mc.StoreRbp.tmp(src), Iv.Neg8(slot), store_rbp.tmp.lt16(src), store_rbp.tmp.res(src),
          stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n)), hs)))

def store_rbp.regs.stack_rel(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +src: U32, +slot: U32,
  +stk: List<&2, Sx.Wasm.Value>, hs: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) ->
  Iv.StackRel(Mc.StoreRbp.regs(rs, src, slot), xbytes, rbp, ctx, stk):
  store_rbp.regs.stack_rel.go(U32.is_lt(slot, 268435456), rs, xbytes, rbp, ctx, src, slot, {==}, stk, hs)

# Spill.slot monotonicity: for 8 <= j < a and no U32 overflow (m + (a - 8) + 1 fits), Spill.slot(ctx, j) < Spill.slot(ctx, a)
def nat.sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.sub.lt_both(a: Nat, b: Nat, c: Nat, hca: {Nat.is_le(c, a) == True{} : Bool}, hab: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: %Equal.sym(Nat, Nat.sub(b, 0n), b, nat.sub.zero(b)) : {Nat.is_lt(0n, _) == True{} : Bool}; hab
    case 1n+p _ 0n: %Equal.sym(Nat, Nat.sub(b, 0n), b, nat.sub.zero(b)) : {Nat.is_lt(1n+p, _) == True{} : Bool}; hab
    case 0n _ 1n+r: K.ff({Nat.is_lt(0n, Nat.sub(b, 1n+r)) == True{} : Bool}, hca)
    case 1n+p 0n 1n+r: K.ff({Nat.is_lt(Nat.sub(p, r), 0n) == True{} : Bool}, hab)
    case 1n+p 1n+q 1n+r: nat.sub.lt_both(p, q, r, hca, hab)

def u32.sub.lt_both(+a: U32, +b: U32, +c: U32, +hca: {U32.is_le(c, a) == True{} : Bool}, +hab: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(a, c), U32.sub(b, c)) == True{} : Bool}:
  +hcb = u32.le.trans(c, a, b, hca, Iv.cmp.lt.le(U32.cmp(a, b), hab))
  +hca_w: {Cmp.is_le(Word.cmp(32n, H.bits(c), H.bits(a))) == True{} : Bool} = (%u32.cmp.bits(c, a) : {Cmp.is_le(_) == True{} : Bool}; hca)
  +hcb_w: {Cmp.is_le(Word.cmp(32n, H.bits(c), H.bits(b))) == True{} : Bool} = (%u32.cmp.bits(c, b) : {Cmp.is_le(_) == True{} : Bool}; hcb)
  +ea = word.to_sub(32n, H.bits(a), H.bits(c), hca_w)
  +eb = word.to_sub(32n, H.bits(b), H.bits(c), hcb_w)
  +hlt: {Nat.is_lt(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))) == True{} : Bool} =
    (%u32.to_nat.bits(b) : {Nat.is_lt(N.to(32n, H.bits(a)), _) == True{} : Bool};
     %u32.to_nat.bits(a) : {Nat.is_lt(_, U32.to_nat(b)) == True{} : Bool}; Q.lt.nat(a, b, hab))
  +hle_n: {Nat.is_le(N.to(32n, H.bits(c)), N.to(32n, H.bits(a))) == True{} : Bool} =
    (%u32.to_nat.bits(a) : {Nat.is_le(N.to(32n, H.bits(c)), _) == True{} : Bool};
     %u32.to_nat.bits(c) : {Nat.is_le(_, U32.to_nat(a)) == True{} : Bool}; Q.le.nat(c, a, hca))
  %Equal.sym(Cmp, U32.cmp(U32.sub(a, c), U32.sub(b, c)), Word.cmp(32n, H.bits(U32.sub(a, c)), H.bits(U32.sub(b, c))), u32.cmp.bits(U32.sub(a, c), U32.sub(b, c))) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, H.bits(U32.sub(a, c)), H.bits(U32.sub(b, c))), Nat.cmp(N.to(32n, H.bits(U32.sub(a, c))), N.to(32n, H.bits(U32.sub(b, c)))), Q.cmp.to(32n, H.bits(U32.sub(a, c)), H.bits(U32.sub(b, c)))) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Word(32n), H.bits(U32.sub(a, c)), Word.sub(32n, H.bits(a), H.bits(c)), Iv.u32.sub.bits(a, c)) : {Cmp.is_lt(Nat.cmp(N.to(32n, _), N.to(32n, H.bits(U32.sub(b, c))))) == True{} : Bool}
  %Equal.sym(Word(32n), H.bits(U32.sub(b, c)), Word.sub(32n, H.bits(b), H.bits(c)), Iv.u32.sub.bits(b, c)) : {Cmp.is_lt(Nat.cmp(N.to(32n, Word.sub(32n, H.bits(a), H.bits(c))), N.to(32n, _))) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Word.sub(32n, H.bits(a), H.bits(c))), Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(c))), ea) : {Nat.is_lt(_, N.to(32n, Word.sub(32n, H.bits(b), H.bits(c)))) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Word.sub(32n, H.bits(b), H.bits(c))), Nat.sub(N.to(32n, H.bits(b)), N.to(32n, H.bits(c))), eb) : {Nat.is_lt(Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(c))), _) == True{} : Bool}
  nat.sub.lt_both(N.to(32n, H.bits(a)), N.to(32n, H.bits(b)), N.to(32n, H.bits(c)), hle_n, hlt)

def nat.le0(r: Nat) -> {Nat.is_le(0n, r) == True{} : Bool}:
  match r:
    case 0n: {==}
    case 1n+_: {==}

def nat.lt.le_succ(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+q: nat.le0(q)
    case 1n+p 0n: K.ff({Nat.is_le(2n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q: nat.lt.le_succ(p, q, h)

def u32.add.as_from(m: U32, x: U32) -> {U32.add(m, x) == U32{N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))))} : U32}:
  match m x:
    case U32{+wm} U32{+wx}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, wm, wx), N.from(32n, Nat.add(N.to(32n, wm), N.to(32n, wx))),
        (%Q.inc.to(32n, wm) : {Word.add(32n, _, wx) == N.from(32n, Nat.add(N.to(32n, wm), N.to(32n, wx))) : Word(32n)};
         %Q.inc.to(32n, wx) : {Word.add(32n, N.from(32n, N.to(32n, wm)), _) == N.from(32n, Nat.add(N.to(32n, wm), N.to(32n, wx))) : Word(32n)};
         N.add(N.to(32n, wm), N.to(32n, wx), 32n)))

def u32.add.lt_r(+m: U32, +x: U32, +y: U32, hxy: {U32.is_lt(x, y) == True{} : Bool}, hnc: {H.carry(m, y) == False{} : Bool}) ->
  {U32.is_lt(U32.add(m, x), U32.add(m, y)) == True{} : Bool}:
  +hfit_y = u32.add.fits(m, y, hnc)
  +hlt_n: {Nat.is_lt(N.to(32n, H.bits(x)), N.to(32n, H.bits(y))) == True{} : Bool} =
    (%u32.to_nat.bits(y) : {Nat.is_lt(N.to(32n, H.bits(x)), _) == True{} : Bool};
     %u32.to_nat.bits(x) : {Nat.is_lt(_, U32.to_nat(y)) == True{} : Bool}; Q.lt.nat(x, y, hxy))
  +hfit_x: {N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x)))) == True{} : Bool} =
    N.fits.le(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))), Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y))),
      K.le.mono(N.to(32n, H.bits(m)), N.to(32n, H.bits(x)), N.to(32n, H.bits(y)), K.lt.weak(N.to(32n, H.bits(x)), N.to(32n, H.bits(y)), hlt_n)), hfit_y)
  %Equal.sym(U32, U32.add(m, x), U32{N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))))}, u32.add.as_from(m, x)) : {U32.is_lt(_, U32.add(m, y)) == True{} : Bool}
  %Equal.sym(U32, U32.add(m, y), U32{N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y))))}, u32.add.as_from(m, y)) : {U32.is_lt(U32{N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))))}, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x)))), N.from(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y))))),
     Nat.cmp(Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))), Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y)))),
     Q.cmp(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))), Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y))), hfit_x, hfit_y)) : {Cmp.is_lt(_) == True{} : Bool}
  nat.le_succ.lt(Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))), Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y))),
    (%K.add.succ(N.to(32n, H.bits(m)), N.to(32n, H.bits(x))) : {Nat.is_le(_, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(y)))) == True{} : Bool};
     K.le.mono(N.to(32n, H.bits(m)), 1n+N.to(32n, H.bits(x)), N.to(32n, H.bits(y)), nat.lt.le_succ(N.to(32n, H.bits(x)), N.to(32n, H.bits(y)), hlt_n))))

def u32.not_lt.le.go(c: Cmp, +a: U32, +b: U32, ec: {U32.cmp(a, b) == c : Cmp}, h: {U32.is_lt(a, b) == False{} : Bool}) ->
  {U32.is_le(b, a) == True{} : Bool}:
  match c:
    case LT{}: K.ft({U32.is_le(b, a) == True{} : Bool}, (%ec : {Cmp.is_lt(_) == False{} : Bool}; h))
    case EQ{}: u32.ge.to_le(a, b, (%Equal.sym(Cmp, U32.cmp(a, b), EQ{}, ec) : {Cmp.is_ge(_) == True{} : Bool}; {==}))
    case GT{}: u32.ge.to_le(a, b, (%Equal.sym(Cmp, U32.cmp(a, b), GT{}, ec) : {Cmp.is_ge(_) == True{} : Bool}; {==}))

def u32.le.refl(x: U32) -> {U32.is_le(x, x) == True{} : Bool}:
  match x:
    case U32{+w}: %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w)) : {Cmp.is_le(_) == True{} : Bool}; {==}

def spill_slot.mono(+ctx: Ob.Ctx, +j: U32, +a: U32,
  hj8: {U32.is_lt(j, 8) == False{} : Bool}, hja: {U32.is_lt(j, a) == True{} : Bool},
  hnc: {H.carry(Ctx.m(ctx), U32.sub(a, 8)) == False{} : Bool},
  hlt_max: {U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(a, 8)), 4294967295) == True{} : Bool}) ->
  {U32.is_lt(Ob.Spill.slot(ctx, j), Ob.Spill.slot(ctx, a)) == True{} : Bool}:
  match ctx:
    case Ob.Ctx{+m, _}:
      +h8j = u32.not_lt.le.go(U32.cmp(j, 8), j, 8, {==}, hj8)
      +hsub = u32.sub.lt_both(j, a, 8, h8j, hja)
      +hadd = u32.add.lt_r(m, U32.sub(j, 8), U32.sub(a, 8), hsub, hnc)
      XMm.u32.lt.inc_lt(U32.add(m, U32.sub(j, 8)), U32.add(m, U32.sub(a, 8)), hadd, hlt_max)

def spill_slot.ge_m1.go(c: Cmp, +m: U32, +t: U32, ec: {U32.cmp(m, t) == c : Cmp},
  hle: {U32.is_le(m, t) == True{} : Bool}, hlt_max: {U32.is_lt(t, 4294967295) == True{} : Bool}) ->
  {U32.is_le(U32.inc(m), U32.inc(t)) == True{} : Bool}:
  match c:
    case LT{}:
      Iv.cmp.lt.le(U32.cmp(U32.inc(m), U32.inc(t)),
        XMm.u32.lt.inc_lt(m, t, (%Equal.sym(Cmp, U32.cmp(m, t), LT{}, ec) : {Cmp.is_lt(_) == True{} : Bool}; {==}), hlt_max))
    case EQ{}:
      +eqm: {m == t : U32} = Q.eq.of(m, t, (%Equal.sym(Cmp, U32.cmp(m, t), EQ{}, ec) : {Cmp.is_eq(_) == True{} : Bool}; {==}))
      %eqm : {U32.is_le(U32.inc(m), U32.inc(_)) == True{} : Bool}
      u32.le.refl(U32.inc(m))
    case GT{}: K.ff({U32.is_le(U32.inc(m), U32.inc(t)) == True{} : Bool}, (%ec : {Cmp.is_le(_) == True{} : Bool}; hle))

def spill_slot.ge_m1(+ctx: Ob.Ctx, +a: U32,
  hnc: {H.carry(Ctx.m(ctx), U32.sub(a, 8)) == False{} : Bool},
  hlt_max: {U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(a, 8)), 4294967295) == True{} : Bool}) ->
  {U32.is_le(U32.inc(Ctx.m(ctx)), Ob.Spill.slot(ctx, a)) == True{} : Bool}:
  match ctx:
    case Ob.Ctx{+m, _}:
      spill_slot.ge_m1.go(U32.cmp(m, U32.add(m, U32.sub(a, 8))), m, U32.add(m, U32.sub(a, 8)), {==},
        u32.ge.to_le(U32.add(m, U32.sub(a, 8)), m, XMm.u32.add.ge_l(m, U32.sub(a, 8), hnc)), hlt_max)

# step.jne_rel8_2: [117, 2] (jne +2, used in Emit.div.fast and Emit.div.slow)
def Jne2.rip(+rs: XE.Regs) -> Word(64n):
  Bool.pick(Word(64n), XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n)))

def step.jne_rel8_2.if(take: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ht: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)) == take : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, Jne2.rip(rs)), xbytes, bits)):
  match take:
    case True{}:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(117), [Sd.Byte.from_u32(2)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ne{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +rip2 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs2 = XE.Regs.set_rip(rs, rip2)
      +efl: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ht)
      +ers2: {XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n))) == rs2 : XE.Regs} =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)) : {XE.Regs.set_rip(rs1, Word.add(64n, _, XW.U64.from_nat(2n))) == rs2 : XE.Regs};
         %Equal.sym(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(2n)), rip2, Mc.add.rip.assoc(rip, 2n, 2n)) : {XE.Regs.set_rip(rs1, _) == rs2 : XE.Regs};
         Mc.regs.set_rip.set_rip(rs, rip1, rip2))
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), True{}, ht) :
        XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), _, rip2, rip1)), xbytes, bits))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), True{}, efl) :
             {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n))), rs2, ers2) :
             {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2), Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_r(e, rs, rs2, xbytes, bits)))))
    case False{}:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(117), [Sd.Byte.from_u32(2)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ne{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +rip2 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +efl: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ht)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), False{}, ht) :
        XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), _, rip2, rip1)), xbytes, bits))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits),
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), False{}, efl) :
             {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs1), Mc.StateOf(e, rs1, xbytes, bits), Mc.state.with_r(e, rs, rs1, xbytes, bits)))))

def step.jne_rel8_2(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, Jne2.rip(rs)), xbytes, bits)):
  step.jne_rel8_2.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), e, rs, xbytes, bits, {==}, cs, hc)

# 3. Bit-vector semantics equivalence: X86 == Wasm
# ------------------------------------------------

# 3.1 xor32 self == 0
def xor.self(n: Nat, w: Word(n)) -> {Word.xor(n, w, w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, False{}, Word.xor(p, t, t), Word.zero(p), xor.self(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, False{}, Word.xor(p, t, t), Word.zero(p), xor.self(p, t))

# 3.2 mul32: zext32(mul64(pad32(a), pad32(b))) == pad32(mul32(a, b))
def mul.from_nat(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.mul(n, a, b) == N.from(n, Nat.mul(N.to(n, a), N.to(n, b))) : Word(n)}:
  %Q.inc.to(n, b) : {Word.mul.go(n, n, a, _, Word.zero(n)) == N.from(n, Nat.mul(N.to(n, a), N.to(n, b))) : Word(n)}
  %K.add.zero(Nat.mul(N.to(n, a), N.to(n, b))) : {Word.mul.go(n, n, a, N.from(n, N.to(n, b)), N.from(n, 0n)) == N.from(n, _) : Word(n)}
  U.mul.go(n, a, n, N.to(n, b), 0n)

def mul32.eq(+a: Word(32n), +b: Word(32n)) ->
  {XW.U64.zext32(Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b))) == Sd.Word.pad(32n, 32n, Word.mul(32n, a, b)) : Word(64n)}:
  +ea = N.to.pad(32n, 32n, a)
  +eb = N.to.pad(32n, 32n, b)
  +em64: {Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)) == N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b))) : Word(64n)} =
    Equal.trans(Word(64n), Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)),
      N.from(64n, Nat.mul(N.to(64n, Sd.Word.pad(32n, 32n, a)), N.to(64n, Sd.Word.pad(32n, 32n, b)))),
      N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b))),
      mul.from_nat(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)),
      (%Equal.sym(Nat, N.to(64n, Sd.Word.pad(32n, 32n, a)), N.to(32n, a), ea) : {N.from(64n, Nat.mul(_, N.to(64n, Sd.Word.pad(32n, 32n, b)))) == N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b))) : Word(64n)};
       %Equal.sym(Nat, N.to(64n, Sd.Word.pad(32n, 32n, b)), N.to(32n, b), eb) : {N.from(64n, Nat.mul(N.to(32n, a), _)) == N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b))) : Word(64n)}; {==}))
  +elo: {XW.U64.lo32(Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b))) == Word.mul(32n, a, b) : Word(32n)} =
    Equal.trans(Word(32n),
      Sd.Word.low(32n, 32n, Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b))),
      Sd.Word.low(32n, 32n, N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b)))),
      Word.mul(32n, a, b),
      Equal.cong(Word(64n), Word(32n), z => Sd.Word.low(32n, 32n, z), Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)),
        N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b))), em64),
      Equal.trans(Word(32n), Sd.Word.low(32n, 32n, N.from(64n, Nat.mul(N.to(32n, a), N.to(32n, b)))),
        N.from(32n, Nat.mul(N.to(32n, a), N.to(32n, b))), Word.mul(32n, a, b),
        N.low(Nat.mul(N.to(32n, a), N.to(32n, b)), 32n, 32n),
        Equal.sym(Word(32n), Word.mul(32n, a, b), N.from(32n, Nat.mul(N.to(32n, a), N.to(32n, b))), mul.from_nat(32n, a, b))))
  Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z),
    XW.U64.lo32(Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b))), Word.mul(32n, a, b), elo)

# 3.3 div_u128(0, a, b) == Some{DivRes{q, r}} when b != 0, matching Wasm Int.div_u / Int.rem_u
def shl_out.zero(n: Nat) -> {Word.shl.out(n, False{}, Word.zero(n)) == (False{}, Word.zero(n)) : Bool & Word(n)}:
  match n:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Bool & Word(p), Word.shl.out(p, False{}, Word.zero(p)), (False{}, Word.zero(p)), shl_out.zero(p)) :
        {Word.shl.out.con(p, False{}, _) == (False{}, Word.zero(1n+p)) : Bool & Word(1n+p)}
      {==}

def nat.gt0.false(m: Nat, h: {Nat.is_gt(0n, m) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match m:
    case 0n: h
    case 1n+_: h

def cmp.zero.ge_false.go(c: Cmp, +n: Nat, +b: Word(n), ec: {Word.cmp(n, Word.zero(n), b) == c : Cmp}, hnz: {Sd.Word.is_zero(n, b) == False{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(n, Word.zero(n), b)) == False{} : Bool}:
  match c:
    case LT{}: %Equal.sym(Cmp, Word.cmp(n, Word.zero(n), b), LT{}, ec) : {Cmp.is_ge(_) == False{} : Bool}; {==}
    case EQ{}:
      +ez: {Word.zero(n) == b : Word(n)} = W.eq.word(n, Word.zero(n), b, ec)
      K.ft({Cmp.is_ge(Word.cmp(n, Word.zero(n), b)) == False{} : Bool},
        Equal.trans(Bool, True{}, Sd.Word.is_zero(n, b), False{},
          (%ez : {True{} == Sd.Word.is_zero(n, _) : Bool};
           Equal.sym(Bool, Cmp.is_eq(Word.cmp(n, Word.zero(n), Word.zero(n))), True{},
             Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, Word.zero(n), Word.zero(n)), EQ{}, W.cmp.same(n, Word.zero(n))))), hnz))
    case GT{}:
      +hgt_w: {Cmp.is_gt(Word.cmp(n, Word.zero(n), b)) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(n, Word.zero(n), b), GT{}, ec) : {Cmp.is_gt(_) == True{} : Bool}; {==})
      +hgt_n: {Nat.is_gt(0n, N.to(n, b)) == True{} : Bool} =
        (%N.to.zero(n) : {Cmp.is_gt(Nat.cmp(_, N.to(n, b))) == True{} : Bool};
         %Q.cmp.to(n, Word.zero(n), b) : {Cmp.is_gt(_) == True{} : Bool}; hgt_w)
      K.ff({Cmp.is_ge(Word.cmp(n, Word.zero(n), b)) == False{} : Bool}, nat.gt0.false(N.to(n, b), hgt_n))

def cmp.zero.ge_false(+n: Nat, +b: Word(n), hnz: {Sd.Word.is_zero(n, b) == False{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(n, Word.zero(n), b)) == False{} : Bool}:
  cmp.zero.ge_false.go(Word.cmp(n, Word.zero(n), b), n, b, {==}, hnz)

def divmod.zero(+n: Nat, m: Nat, +b: Word(n), +hnz: {Sd.Word.is_zero(n, b) == False{} : Bool}) ->
  {Sd.Word.divmod(n, m, Word.zero(m), b) == (Word.zero(m), Word.zero(n)) : Word(m) & Word(n)}:
  match m:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Word(p) & Word(n), Sd.Word.divmod(n, p, Word.zero(p), b), (Word.zero(p), Word.zero(n)), divmod.zero(n, p, b, hnz)) :
        {Sd.Word.divmod.rec(p, n, False{}, b, _) == (Word.zero(1n+p), Word.zero(n)) : Word(1n+p) & Word(n)}
      %Equal.sym(Bool & Word(n), Word.shl.out(n, False{}, Word.zero(n)), (False{}, Word.zero(n)), shl_out.zero(n)) :
        {Sd.Word.divmod.shl(p, n, Word.zero(p), b, _) == (Word.zero(1n+p), Word.zero(n)) : Word(1n+p) & Word(n)}
      %Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, Word.zero(n), b)), False{}, cmp.zero.ge_false(n, b, hnz)) :
        {Sd.Word.divmod.fin(p, n, Word.zero(p), Word.zero(n), b, _) == (Word.zero(1n+p), Word.zero(n)) : Word(1n+p) & Word(n)}
      {==}

def divmod.fin.cat(-p: Nat, +k: Nat, +n: Nat, +q: Word(p), +s: Word(n), +b: Word(n), g: Bool) ->
  {Sd.Word.divmod.fin(Nat.add(p, k), n, Sd.Word.cat(p, k, q, Word.zero(k)), s, b, g) ==
   (Sd.Word.cat(1n+p, k, Pair.fst(Word(1n+p), Word(n), Sd.Word.divmod.fin(p, n, q, s, b, g)), Word.zero(k)),
    Pair.snd(Word(1n+p), Word(n), Sd.Word.divmod.fin(p, n, q, s, b, g))) : Word(1n+Nat.add(p, k)) & Word(n)}:
  match g:
    case True{}: {==}
    case False{}: {==}

def divmod.shl.cat(-p: Nat, +k: Nat, +n: Nat, +q: Word(p), +b: Word(n), ts: Bool & Word(n)) ->
  {Sd.Word.divmod.shl(Nat.add(p, k), n, Sd.Word.cat(p, k, q, Word.zero(k)), b, ts) ==
   (Sd.Word.cat(1n+p, k, Pair.fst(Word(1n+p), Word(n), Sd.Word.divmod.shl(p, n, q, b, ts)), Word.zero(k)),
    Pair.snd(Word(1n+p), Word(n), Sd.Word.divmod.shl(p, n, q, b, ts))) : Word(1n+Nat.add(p, k)) & Word(n)}:
  match ts:
    case (t, +s): divmod.fin.cat(p, k, n, q, s, b, Bool.or(t, Cmp.is_ge(Word.cmp(n, s, b))))

def divmod.rec.cat(-p: Nat, +k: Nat, +n: Nat, +a0: Bool, +b: Word(n), qr: Word(p) & Word(n)) ->
  {Sd.Word.divmod.rec(Nat.add(p, k), n, a0, b, (Sd.Word.cat(p, k, Pair.fst(Word(p), Word(n), qr), Word.zero(k)), Pair.snd(Word(p), Word(n), qr))) ==
   (Sd.Word.cat(1n+p, k, Pair.fst(Word(1n+p), Word(n), Sd.Word.divmod.rec(p, n, a0, b, qr)), Word.zero(k)),
    Pair.snd(Word(1n+p), Word(n), Sd.Word.divmod.rec(p, n, a0, b, qr))) : Word(1n+Nat.add(p, k)) & Word(n)}:
  match qr:
    case (q, r): divmod.shl.cat(p, k, n, q, b, Word.shl.out(n, a0, r))

def divmod.cat_zero(+n: Nat, m: Nat, +k: Nat, a: Word(m), +b: Word(n), +hnz: {Sd.Word.is_zero(n, b) == False{} : Bool}) ->
  {Sd.Word.divmod(n, Nat.add(m, k), Sd.Word.cat(m, k, a, Word.zero(k)), b) ==
   (Sd.Word.cat(m, k, Pair.fst(Word(m), Word(n), Sd.Word.divmod(n, m, a, b)), Word.zero(k)),
    Pair.snd(Word(m), Word(n), Sd.Word.divmod(n, m, a, b))) : Word(Nat.add(m, k)) & Word(n)}:
  match m a:
    case 0n WNil{}: divmod.zero(n, k, b, hnz)
    case 1n++p WCon{+a0, +hi}:
      +ih = divmod.cat_zero(n, p, k, hi, b, hnz)
      Equal.trans(Word(1n+Nat.add(p, k)) & Word(n),
        Sd.Word.divmod.rec(Nat.add(p, k), n, a0, b, Sd.Word.divmod(n, Nat.add(p, k), Sd.Word.cat(p, k, hi, Word.zero(k)), b)),
        Sd.Word.divmod.rec(Nat.add(p, k), n, a0, b, (Sd.Word.cat(p, k, Pair.fst(Word(p), Word(n), Sd.Word.divmod(n, p, hi, b)), Word.zero(k)), Pair.snd(Word(p), Word(n), Sd.Word.divmod(n, p, hi, b)))),
        (Sd.Word.cat(1n+p, k, Pair.fst(Word(1n+p), Word(n), Sd.Word.divmod.rec(p, n, a0, b, Sd.Word.divmod(n, p, hi, b))), Word.zero(k)),
         Pair.snd(Word(1n+p), Word(n), Sd.Word.divmod.rec(p, n, a0, b, Sd.Word.divmod(n, p, hi, b)))),
        Equal.cong(Word(Nat.add(p, k)) & Word(n), Word(1n+Nat.add(p, k)) & Word(n), z => Sd.Word.divmod.rec(Nat.add(p, k), n, a0, b, z),
          Sd.Word.divmod(n, Nat.add(p, k), Sd.Word.cat(p, k, hi, Word.zero(k)), b),
          (Sd.Word.cat(p, k, Pair.fst(Word(p), Word(n), Sd.Word.divmod(n, p, hi, b)), Word.zero(k)), Pair.snd(Word(p), Word(n), Sd.Word.divmod(n, p, hi, b))), ih),
        divmod.rec.cat(p, k, n, a0, b, Sd.Word.divmod(n, p, hi, b)))

def div_u128.zero(+a: Word(64n), +b: Word(64n), +hnz: {Sd.Word.is_zero(64n, b) == False{} : Bool}) ->
  {XW.U64.div_u128(Word.zero(64n), a, b) ==
   Some{XW.DivRes{Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, a, b)),
                  Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, a, b))}} : Maybe<&2, XW.DivRes>}:
  +q = Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, a, b))
  +r = Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, a, b))
  %Equal.sym(Bool, Sd.Word.is_zero(64n, b), False{}, hnz) :
    {XW.U64.div128.if(_, Word.zero(64n), a, b) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>}
  %Equal.sym(Word(128n) & Word(64n), Sd.Word.divmod(64n, 128n, Sd.Word.cat(64n, 64n, a, Word.zero(64n)), b),
     (Sd.Word.cat(64n, 64n, q, Word.zero(64n)), r), divmod.cat_zero(64n, 64n, 64n, a, b, hnz)) :
    {XW.U64.div128.qr(_) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>}
  %Equal.sym(Word(64n) & Word(64n), Sd.Word.split(64n, 64n, Sd.Word.cat(64n, 64n, q, Word.zero(64n))),
     (q, Word.zero(64n)), X.split.cat(64n, 64n, q, Word.zero(64n))) :
    {XW.U64.div128.split(_, r) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>}
  {==}

# 3.4 cmp.eq: Sd.Word.is_zero(n, Word.sub(n, a, b)) == In.Int.is_eq(n, a, b)
def cmp.eq.false.go(z: Bool, +n: Nat, +a: Word(n), +b: Word(n), ez: {Sd.Word.is_zero(n, Word.sub(n, a, b)) == z : Bool},
  heq: {Cmp.is_eq(Word.cmp(n, a, b)) == False{} : Bool}) ->
  {Sd.Word.is_zero(n, Word.sub(n, a, b)) == False{} : Bool}:
  match z:
    case False{}: ez
    case True{}:
      +es0: {Word.sub(n, a, b) == Word.zero(n) : Word(n)} = W.eq.word(n, Word.sub(n, a, b), Word.zero(n), W.is_eq.cmp(Word.cmp(n, Word.sub(n, a, b), Word.zero(n)), ez))
      +eab: {a == b : Word(n)} =
        Equal.trans(Word(n), a, Word.add(n, Word.sub(n, a, b), b), b,
          Equal.sym(Word(n), Word.add(n, Word.sub(n, a, b), b), a, N.sub.add(n, a, b, True{})),
          Equal.trans(Word(n), Word.add(n, Word.sub(n, a, b), b), Word.add(n, Word.zero(n), b), b,
            Equal.cong(Word(n), Word(n), z1 => Word.add(n, z1, b), Word.sub(n, a, b), Word.zero(n), es0), N.zero.add(n, b)))
      K.ft({Sd.Word.is_zero(n, Word.sub(n, a, b)) == False{} : Bool},
        Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp(n, a, b)), False{},
          (%eab : {True{} == Cmp.is_eq(Word.cmp(n, a, _)) : Bool};
           Equal.sym(Bool, Cmp.is_eq(Word.cmp(n, a, a)), True{}, Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, a, a), EQ{}, W.cmp.same(n, a)))), heq))

def cmp.eq.if(eq: Bool, +n: Nat, +a: Word(n), +b: Word(n), +heq: {Cmp.is_eq(Word.cmp(n, a, b)) == eq : Bool}) ->
  {Sd.Word.is_zero(n, Word.sub(n, a, b)) == eq : Bool}:
  match eq:
    case True{}:
      +eab: {a == b : Word(n)} = W.eq.word(n, a, b, W.is_eq.cmp(Word.cmp(n, a, b), heq))
      %eab : {Sd.Word.is_zero(n, Word.sub(n, a, _)) == True{} : Bool}
      %Equal.sym(Word(n), Word.sub(n, a, a), Word.zero(n), St.sub.self(n, a)) : {Sd.Word.is_zero(n, _) == True{} : Bool}
      Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, Word.zero(n), Word.zero(n)), EQ{}, W.cmp.same(n, Word.zero(n)))
    case False{}:
      cmp.eq.false.go(Sd.Word.is_zero(n, Word.sub(n, a, b)), n, a, b, {==}, heq)

def cmp.eq(+n: Nat, +a: Word(n), +b: Word(n)) -> {Sd.Word.is_zero(n, Word.sub(n, a, b)) == In.Int.is_eq(n, a, b) : Bool}:
  cmp.eq.if(Cmp.is_eq(Word.cmp(n, a, b)), n, a, b, {==})

# 3.5 cmp.ge_s: Cond.holds(Cond.ge, Flags.sub(64n, a, b, a - b)) == In.Int.is_ge_s(64n, a, b)
def msb.cat1.gen(n: Nat, a: Word(n), +b: Bool) -> {Sd.Word.msb(Nat.add(n, 1n), W.cat(n, 1n, a, WCon{b, WNil{}})) == b : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{+h, +t}:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{h, W.cat(p, 1n, t, WCon{b, WNil{}})}),
        Sd.Word.msb(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{b, WNil{}})), b,
        Mc.msb.con(p, h, W.cat(p, 1n, t, WCon{b, WNil{}})),
        msb.cat1.gen(p, t, b))

def xor.zero(n: Nat, a: Word(n)) -> {Word.xor(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, False{}, Word.xor(p, t, Word.zero(p)), t, xor.zero(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, True{}, Word.xor(p, t, Word.zero(p)), t, xor.zero(p, t))

def xor.top64(+al: Word(63n), ah: Bool) ->
  {Word.xor(64n, W.cat(63n, 1n, al, WCon{ah, WNil{}}), Sd.Word.top(64n)) == W.cat(63n, 1n, al, WCon{Bool.not(ah), WNil{}}) : Word(64n)}:
  match ah:
    case False{}:
      Equal.trans(Word(64n),
        Word.xor(64n, W.cat(63n, 1n, al, WCon{False{}, WNil{}}), W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}})),
        W.cat(63n, 1n, Word.xor(63n, al, Word.zero(63n)), WCon{True{}, WNil{}}),
        W.cat(63n, 1n, al, WCon{True{}, WNil{}}),
        W.xor.cat(63n, 1n, al, Word.zero(63n), WCon{False{}, WNil{}}, WCon{True{}, WNil{}}),
        Equal.cong(Word(63n), Word(64n), z => W.cat(63n, 1n, z, WCon{True{}, WNil{}}), Word.xor(63n, al, Word.zero(63n)), al, xor.zero(63n, al)))
    case True{}:
      Equal.trans(Word(64n),
        Word.xor(64n, W.cat(63n, 1n, al, WCon{True{}, WNil{}}), W.cat(63n, 1n, Word.zero(63n), WCon{True{}, WNil{}})),
        W.cat(63n, 1n, Word.xor(63n, al, Word.zero(63n)), WCon{False{}, WNil{}}),
        W.cat(63n, 1n, al, WCon{False{}, WNil{}}),
        W.xor.cat(63n, 1n, al, Word.zero(63n), WCon{True{}, WNil{}}, WCon{True{}, WNil{}}),
        Equal.cong(Word(63n), Word(64n), z => W.cat(63n, 1n, z, WCon{False{}, WNil{}}), Word.xor(63n, al, Word.zero(63n)), al, xor.zero(63n, al)))

def cmp_ge_s.bits(sa: Bool, sb: Bool, c: Cmp) ->
  {XW.Bit.eq(
     Sd.Word.msb(1n, Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, Cmp.is_ge(c))),
     Bool.and(Bool.xor(sa, sb), Bool.xor(Sd.Word.msb(1n, Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, Cmp.is_ge(c))), sa))) ==
   Cmp.is_ge(W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), c)) : Bool}:
  match sa sb c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def msb.cat1.w1(+n: Nat, +a: Word(n), b: Word(1n)) -> {Sd.Word.msb(Nat.add(n, 1n), W.cat(n, 1n, a, b)) == Sd.Word.msb(1n, b) : Bool}:
  match b:
    case WCon{bit, WNil{}}: msb.cat1.gen(n, a, bit)

def cmp.ge_s.go(+a: Word(64n), +b: Word(64n), ha: Word(1n), hb: Word(1n),
  ea: {Sd.Word.high(63n, 1n, a) == ha : Word(1n)}, eb: {Sd.Word.high(63n, 1n, b) == hb : Word(1n)}) ->
  {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == In.Int.is_ge_s(64n, a, b) : Bool}:
  match ha hb:
    case WCon{+sa, WNil{}} WCon{+sb, WNil{}}:
      +al = Sd.Word.low(63n, 1n, a)
      +bl = Sd.Word.low(63n, 1n, b)
      +e_a: {W.cat(63n, 1n, al, WCon{sa, WNil{}}) == a : Word(64n)} = (%ea : {W.cat(63n, 1n, al, _) == a : Word(64n)}; W.cat.eta(63n, 1n, a))
      +e_b: {W.cat(63n, 1n, bl, WCon{sb, WNil{}}) == b : Word(64n)} = (%eb : {W.cat(63n, 1n, bl, _) == b : Word(64n)}; W.cat.eta(63n, 1n, b))
      %e_a : {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, _, b, Word.sub(64n, _, b))) == In.Int.is_ge_s(64n, _, b) : Bool}
      %e_b : {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), _, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), _))) ==
              In.Int.is_ge_s(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), _) : Bool}
      +e_out: {W.out(63n, al, bl, True{}, True{}) == Cmp.is_ge(Word.cmp(63n, al, bl)) : Bool} =
        Equal.trans(Bool, W.out(63n, al, bl, True{}, True{}), W.over(Word.cmp(63n, al, bl), True{}), Cmp.is_ge(Word.cmp(63n, al, bl)),
          W.out.cmp(63n, al, bl, True{}), H.over.ge(Word.cmp(63n, al, bl)))
      +rw = Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, Cmp.is_ge(Word.cmp(63n, al, bl)))
      +e_sub: {Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})) ==
               W.cat(63n, 1n, Word.sub(63n, al, bl), rw) : Word(64n)} =
        Equal.trans(Word(64n),
          Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})),
          W.cat(63n, 1n, Word.sub(63n, al, bl), Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, W.out(63n, al, bl, True{}, True{}))),
          W.cat(63n, 1n, Word.sub(63n, al, bl), rw),
          W.adc.cat(63n, 1n, al, bl, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, True{}),
          Equal.cong(Bool, Word(64n), z => W.cat(63n, 1n, Word.sub(63n, al, bl), Word.adc(1n, WCon{sa, WNil{}}, WCon{sb, WNil{}}, True{}, z)),
            W.out(63n, al, bl, True{}, True{}), Cmp.is_ge(Word.cmp(63n, al, bl)), e_out))
      +e_sr: {Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))) == Sd.Word.msb(1n, rw) : Bool} =
        Equal.trans(Bool,
          Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))),
          Sd.Word.msb(64n, W.cat(63n, 1n, Word.sub(63n, al, bl), rw)),
          Sd.Word.msb(1n, rw),
          Equal.cong(Word(64n), Bool, z => Sd.Word.msb(64n, z),
            Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})),
            W.cat(63n, 1n, Word.sub(63n, al, bl), rw), e_sub),
          msb.cat1.w1(63n, Word.sub(63n, al, bl), rw))
      %Equal.sym(Bool, Sd.Word.msb(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}})), sa, msb.cat1.gen(63n, al, sa)) :
        {XW.Bit.eq(Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))),
           Bool.and(Bool.xor(_, Sd.Word.msb(64n, W.cat(63n, 1n, bl, WCon{sb, WNil{}}))), Bool.xor(Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))), _))) ==
         In.Int.is_ge_s(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})) : Bool}
      %Equal.sym(Bool, Sd.Word.msb(64n, W.cat(63n, 1n, bl, WCon{sb, WNil{}})), sb, msb.cat1.gen(63n, bl, sb)) :
        {XW.Bit.eq(Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))),
           Bool.and(Bool.xor(sa, _), Bool.xor(Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))), sa))) ==
         In.Int.is_ge_s(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})) : Bool}
      %Equal.sym(Bool, Sd.Word.msb(64n, Word.sub(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}}))),
         Sd.Word.msb(1n, rw), e_sr) :
        {XW.Bit.eq(_, Bool.and(Bool.xor(sa, sb), Bool.xor(_, sa))) ==
         In.Int.is_ge_s(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), W.cat(63n, 1n, bl, WCon{sb, WNil{}})) : Bool}
      %Equal.sym(Word(64n), Word.xor(64n, W.cat(63n, 1n, al, WCon{sa, WNil{}}), Sd.Word.top(64n)), W.cat(63n, 1n, al, WCon{Bool.not(sa), WNil{}}), xor.top64(al, sa)) :
        {XW.Bit.eq(Sd.Word.msb(1n, rw), Bool.and(Bool.xor(sa, sb), Bool.xor(Sd.Word.msb(1n, rw), sa))) ==
         Cmp.is_ge(Word.cmp(64n, _, Word.xor(64n, W.cat(63n, 1n, bl, WCon{sb, WNil{}}), Sd.Word.top(64n)))) : Bool}
      %Equal.sym(Word(64n), Word.xor(64n, W.cat(63n, 1n, bl, WCon{sb, WNil{}}), Sd.Word.top(64n)), W.cat(63n, 1n, bl, WCon{Bool.not(sb), WNil{}}), xor.top64(bl, sb)) :
        {XW.Bit.eq(Sd.Word.msb(1n, rw), Bool.and(Bool.xor(sa, sb), Bool.xor(Sd.Word.msb(1n, rw), sa))) ==
         Cmp.is_ge(Word.cmp(64n, W.cat(63n, 1n, al, WCon{Bool.not(sa), WNil{}}), _)) : Bool}
      %Equal.sym(Cmp, Word.cmp(64n, W.cat(63n, 1n, al, WCon{Bool.not(sa), WNil{}}), W.cat(63n, 1n, bl, WCon{Bool.not(sb), WNil{}})),
         W.seq(Word.cmp(1n, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}}), Word.cmp(63n, al, bl)),
         W.cmp.cat(63n, 1n, al, bl, WCon{Bool.not(sa), WNil{}}, WCon{Bool.not(sb), WNil{}})) :
        {XW.Bit.eq(Sd.Word.msb(1n, rw), Bool.and(Bool.xor(sa, sb), Bool.xor(Sd.Word.msb(1n, rw), sa))) == Cmp.is_ge(_) : Bool}
      cmp_ge_s.bits(sa, sb, Word.cmp(63n, al, bl))

def cmp.ge_s(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ge{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == In.Int.is_ge_s(64n, a, b) : Bool}:
  cmp.ge_s.go(a, b, Sd.Word.high(63n, 1n, a), Sd.Word.high(63n, 1n, b), {==}, {==})

# 3.6 Shifts: Int.mod_width(64n, b) == Word.to_nat(6n, low(6, 58, b)) & 32-bit shifts
def nat.double.add(a: Nat, b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 2n+z, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), nat.double.add(p, b))

def nat.double.sub(a: Nat, b: Nat) -> {Nat.double(Nat.sub(a, b)) == Nat.sub(Nat.double(a), Nat.double(b)) : Nat}:
  match a b:
    case 0n _: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: nat.double.sub(p, q)

def nat.double.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == Nat.is_le(a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.double.le(p, q)

def nat.double.ge(a: Nat, b: Nat) -> {Nat.is_ge(Nat.double(a), Nat.double(b)) == Nat.is_ge(a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.double.ge(p, q)

def nat.double.ge_succ(a: Nat, b: Nat) -> {Nat.is_ge(1n+Nat.double(a), Nat.double(b)) == Nat.is_ge(a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.double.ge_succ(p, q)

def nat.sub.succ_l(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: K.ff({Nat.sub(1n, 1n+q) == 1n+0n : Nat}, h)
    case 1n+p 0n: {==}
    case 1n+p 1n+q: nat.sub.succ_l(p, q, h)

def mod_step.double.go(g: Bool, +k: Nat, +v: Nat) ->
  {Bool.pick(Nat, g, Nat.sub(Nat.double(v), Nat.double(k)), Nat.double(v)) == Nat.double(Bool.pick(Nat, g, Nat.sub(v, k), v)) : Nat}:
  match g:
    case True{}: Equal.sym(Nat, Nat.double(Nat.sub(v, k)), Nat.sub(Nat.double(v), Nat.double(k)), nat.double.sub(v, k))
    case False{}: {==}

def mod_step.double(+k: Nat, +v: Nat) ->
  {In.Int.mod_width.step(Nat.double(k), Nat.double(v)) == Nat.double(In.Int.mod_width.step(k, v)) : Nat}:
  %Equal.sym(Bool, Nat.is_ge(Nat.double(v), Nat.double(k)), Nat.is_ge(v, k), nat.double.ge(v, k)) :
    {Bool.pick(Nat, _, Nat.sub(Nat.double(v), Nat.double(k)), Nat.double(v)) == Nat.double(Bool.pick(Nat, Nat.is_ge(v, k), Nat.sub(v, k), v)) : Nat}
  mod_step.double.go(Nat.is_ge(v, k), k, v)

def mod_step.double_succ.go(g: Bool, +k: Nat, +v: Nat, hg: {Nat.is_ge(v, k) == g : Bool}) ->
  {Bool.pick(Nat, g, Nat.sub(1n+Nat.double(v), Nat.double(k)), 1n+Nat.double(v)) == 1n+Nat.double(Bool.pick(Nat, g, Nat.sub(v, k), v)) : Nat}:
  match g:
    case True{}:
      +h2: {Nat.is_ge(Nat.double(v), Nat.double(k)) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_ge(Nat.double(v), Nat.double(k)), Nat.is_ge(v, k), nat.double.ge(v, k)) : {_ == True{} : Bool}; hg)
      Equal.trans(Nat, Nat.sub(1n+Nat.double(v), Nat.double(k)), 1n+Nat.sub(Nat.double(v), Nat.double(k)), 1n+Nat.double(Nat.sub(v, k)),
        nat.sub.succ_l(Nat.double(v), Nat.double(k), h2),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(Nat.double(v), Nat.double(k)), Nat.double(Nat.sub(v, k)), Equal.sym(Nat, Nat.double(Nat.sub(v, k)), Nat.sub(Nat.double(v), Nat.double(k)), nat.double.sub(v, k))))
    case False{}: {==}

def mod_step.double_succ(+k: Nat, +v: Nat) ->
  {In.Int.mod_width.step(Nat.double(k), 1n+Nat.double(v)) == 1n+Nat.double(In.Int.mod_width.step(k, v)) : Nat}:
  %Equal.sym(Bool, Nat.is_ge(1n+Nat.double(v), Nat.double(k)), Nat.is_ge(v, k), nat.double.ge_succ(v, k)) :
    {Bool.pick(Nat, _, Nat.sub(1n+Nat.double(v), Nat.double(k)), 1n+Nat.double(v)) == 1n+Nat.double(Bool.pick(Nat, Nat.is_ge(v, k), Nat.sub(v, k), v)) : Nat}
  mod_step.double_succ.go(Nat.is_ge(v, k), k, v, {==})

def FoldMod(+n: Nat, m: Nat, w: Word(m), +init: Nat) -> Nat:
  match m w:
    case 0n WNil{}: init
    case 1n+p WCon{False{}, t}: In.Int.mod_width.step(n, Nat.double(FoldMod(n, p, t, init)))
    case 1n+p WCon{True{}, t}: In.Int.mod_width.step(n, 1n+Nat.double(FoldMod(n, p, t, init)))

def mod_width.cat(+n: Nat, m: Nat, +k: Nat, lo: Word(m), +hi: Word(k)) ->
  {In.Int.mod_width.go(n, Nat.add(m, k), W.cat(m, k, lo, hi)) == FoldMod(n, m, lo, In.Int.mod_width.go(n, k, hi)) : Nat}:
  match m lo:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, z => In.Int.mod_width.step(n, Nat.double(z)),
        In.Int.mod_width.go(n, Nat.add(p, k), W.cat(p, k, t, hi)), FoldMod(n, p, t, In.Int.mod_width.go(n, k, hi)),
        mod_width.cat(n, p, k, t, hi))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, z => In.Int.mod_width.step(n, 1n+Nat.double(z)),
        In.Int.mod_width.go(n, Nat.add(p, k), W.cat(p, k, t, hi)), FoldMod(n, p, t, In.Int.mod_width.go(n, k, hi)),
        mod_width.cat(n, p, k, t, hi))

def nat.sub.lt_of_add(p: Nat, q: Nat, r: Nat, hge: {Nat.is_ge(p, q) == True{} : Bool}, hlt: {Nat.is_le(p, Nat.add(q, r)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(p, q), r) == True{} : Bool}:
  match p q:
    case 0n 0n: nat.le0(r)
    case 0n 1n+_: nat.le0(r)
    case 1n+a 0n: hlt
    case 1n+a 1n+b: nat.sub.lt_of_add(a, b, r, hge, hlt)

def nat.double.is_add(k: Nat) -> {Nat.double(k) == Nat.add(k, k) : Nat}:
  match k:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), nat.double.is_add(p)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p))))

def nat.lt.double_lt(v: Nat, n: Nat, h: {Nat.is_lt(v, n) == True{} : Bool}) -> {Nat.is_lt(Nat.double(v), Nat.double(n)) == True{} : Bool}:
  match v n:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+p 0n: K.ff({Nat.is_lt(Nat.double(1n+p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q: nat.lt.double_lt(p, q, h)

def nat.lt.double_succ_lt(v: Nat, n: Nat, h: {Nat.is_lt(v, n) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(v), Nat.double(n)) == True{} : Bool}:
  match v n:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+p 0n: K.ff({Nat.is_lt(1n+Nat.double(1n+p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q: nat.lt.double_succ_lt(p, q, h)

def nat.lt_succ.le(p: Nat, k: Nat, h: {Nat.is_lt(p, 1n+k) == True{} : Bool}) -> {Nat.is_le(p, k) == True{} : Bool}:
  match p k:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+a 0n: K.ff({Nat.is_le(1n+a, 0n) == True{} : Bool}, nat.lt0.false(a, h))
    case 1n+a 1n+b: nat.lt_succ.le(a, b, h)

def mod_step.lt.sub(x: Nat, n: Nat, hge: {Nat.is_ge(x, n) == True{} : Bool}, hlt: {Nat.is_lt(x, Nat.double(n)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(x, n), n) == True{} : Bool}:
  match x n:
    case _ 0n: hlt
    case 0n 1n+q: K.ff({Nat.is_lt(0n, 1n+q) == True{} : Bool}, hge)
    case 1n++p 1n++q:
      +hp_le: {Nat.is_le(p, Nat.add(q, q)) == True{} : Bool} =
        (%nat.double.is_add(q) : {Nat.is_le(p, _) == True{} : Bool}; nat.lt_succ.le(p, Nat.double(q), hlt))
      nat.le.lt_succ(Nat.sub(p, q), q, nat.sub.lt_of_add(p, q, q, hge, hp_le))

def cmp.not_ge.lt(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ft({False{} == True{} : Bool}, h)
    case GT{}: K.ft({False{} == True{} : Bool}, h)

def mod_step.lt.go(g: Bool, +n: Nat, +x: Nat, +hg: {Nat.is_ge(x, n) == g : Bool}, hlt: {Nat.is_lt(x, Nat.double(n)) == True{} : Bool}) ->
  {Nat.is_lt(In.Int.mod_width.step(n, x), n) == True{} : Bool}:
  match g:
    case True{}:
      %Equal.sym(Bool, Nat.is_ge(x, n), True{}, hg) : {Nat.is_lt(Bool.pick(Nat, _, Nat.sub(x, n), x), n) == True{} : Bool}
      mod_step.lt.sub(x, n, hg, hlt)
    case False{}:
      %Equal.sym(Bool, Nat.is_ge(x, n), False{}, hg) : {Nat.is_lt(Bool.pick(Nat, _, Nat.sub(x, n), x), n) == True{} : Bool}
      cmp.not_ge.lt(Nat.cmp(x, n), hg)

def mod_step.lt(+n: Nat, +x: Nat, hlt: {Nat.is_lt(x, Nat.double(n)) == True{} : Bool}) ->
  {Nat.is_lt(In.Int.mod_width.step(n, x), n) == True{} : Bool}:
  mod_step.lt.go(Nat.is_ge(x, n), n, x, {==}, hlt)

def mod_width.go.lt(+n: Nat, m: Nat, w: Word(m), hn: {Nat.is_lt(0n, n) == True{} : Bool}) ->
  {Nat.is_lt(In.Int.mod_width.go(n, m, w), n) == True{} : Bool}:
  match m w:
    case 0n WNil{}: hn
    case 1n++p WCon{False{}, +t}: mod_step.lt(n, Nat.double(In.Int.mod_width.go(n, p, t)), nat.lt.double_lt(In.Int.mod_width.go(n, p, t), n, mod_width.go.lt(n, p, t, hn)))
    case 1n++p WCon{True{}, +t}: mod_step.lt(n, 1n+Nat.double(In.Int.mod_width.go(n, p, t)), nat.lt.double_succ_lt(In.Int.mod_width.go(n, p, t), n, mod_width.go.lt(n, p, t, hn)))

def fold_mod.halve(+k: Nat, m: Nat, w: Word(m), +init: Nat) ->
  {In.Int.mod_width.step(k, FoldMod(Nat.double(k), m, w, init)) == FoldMod(k, m, w, In.Int.mod_width.step(k, init)) : Nat}:
  match m w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      +y = FoldMod(Nat.double(k), p, t, init)
      Equal.trans(Nat,
        In.Int.mod_width.step(k, In.Int.mod_width.step(Nat.double(k), Nat.double(y))),
        In.Int.mod_width.step(k, Nat.double(In.Int.mod_width.step(k, y))),
        In.Int.mod_width.step(k, Nat.double(FoldMod(k, p, t, In.Int.mod_width.step(k, init)))),
        Equal.cong(Nat, Nat, z => In.Int.mod_width.step(k, z), In.Int.mod_width.step(Nat.double(k), Nat.double(y)), Nat.double(In.Int.mod_width.step(k, y)), mod_step.double(k, y)),
        Equal.cong(Nat, Nat, z => In.Int.mod_width.step(k, Nat.double(z)), In.Int.mod_width.step(k, y), FoldMod(k, p, t, In.Int.mod_width.step(k, init)), fold_mod.halve(k, p, t, init)))
    case 1n++p WCon{True{}, +t}:
      +y = FoldMod(Nat.double(k), p, t, init)
      Equal.trans(Nat,
        In.Int.mod_width.step(k, In.Int.mod_width.step(Nat.double(k), 1n+Nat.double(y))),
        In.Int.mod_width.step(k, 1n+Nat.double(In.Int.mod_width.step(k, y))),
        In.Int.mod_width.step(k, 1n+Nat.double(FoldMod(k, p, t, In.Int.mod_width.step(k, init)))),
        Equal.cong(Nat, Nat, z => In.Int.mod_width.step(k, z), In.Int.mod_width.step(Nat.double(k), 1n+Nat.double(y)), 1n+Nat.double(In.Int.mod_width.step(k, y)), mod_step.double_succ(k, y)),
        Equal.cong(Nat, Nat, z => In.Int.mod_width.step(k, 1n+Nat.double(z)), In.Int.mod_width.step(k, y), FoldMod(k, p, t, In.Int.mod_width.step(k, init)), fold_mod.halve(k, p, t, init)))

def Pow2(j: Nat) -> Nat:
  match j:
    case 0n: 1n
    case 1n+p: Nat.double(Pow2(p))

def nat.lt1.zero(x: Nat, h: {Nat.is_lt(x, 1n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: K.ff({1n+p == 0n : Nat}, nat.lt0.false(p, h))

def fold_mod.pow2(j: Nat, w: Word(j), +init: Nat, hlt: {Nat.is_lt(init, Pow2(j)) == True{} : Bool}) ->
  {FoldMod(Pow2(j), j, w, init) == Word.to_nat(j, w) : Nat}:
  match j w:
    case 0n WNil{}: nat.lt1.zero(init, hlt)
    case 1n++p WCon{False{}, +t}:
      +k = Pow2(p)
      +y = FoldMod(Nat.double(k), p, t, init)
      Equal.trans(Nat,
        In.Int.mod_width.step(Nat.double(k), Nat.double(y)),
        Nat.double(In.Int.mod_width.step(k, y)),
        Nat.double(Word.to_nat(p, t)),
        mod_step.double(k, y),
        Equal.cong(Nat, Nat, z => Nat.double(z), In.Int.mod_width.step(k, y), Word.to_nat(p, t),
          Equal.trans(Nat, In.Int.mod_width.step(k, y), FoldMod(k, p, t, In.Int.mod_width.step(k, init)), Word.to_nat(p, t),
            fold_mod.halve(k, p, t, init), fold_mod.pow2(p, t, In.Int.mod_width.step(k, init), mod_step.lt(k, init, hlt)))))
    case 1n++p WCon{True{}, +t}:
      +k = Pow2(p)
      +y = FoldMod(Nat.double(k), p, t, init)
      Equal.trans(Nat,
        In.Int.mod_width.step(Nat.double(k), 1n+Nat.double(y)),
        1n+Nat.double(In.Int.mod_width.step(k, y)),
        1n+Nat.double(Word.to_nat(p, t)),
        mod_step.double_succ(k, y),
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), In.Int.mod_width.step(k, y), Word.to_nat(p, t),
          Equal.trans(Nat, In.Int.mod_width.step(k, y), FoldMod(k, p, t, In.Int.mod_width.step(k, init)), Word.to_nat(p, t),
            fold_mod.halve(k, p, t, init), fold_mod.pow2(p, t, In.Int.mod_width.step(k, init), mod_step.lt(k, init, hlt)))))

def mod_width.w64(+b: Word(64n)) -> {In.Int.mod_width(64n, b) == Word.to_nat(6n, Sd.Word.low(6n, 58n, b)) : Nat}:
  +lo = Sd.Word.low(6n, 58n, b)
  +hi = Sd.Word.high(6n, 58n, b)
  %W.cat.eta(6n, 58n, b) : {In.Int.mod_width.go(64n, 64n, _) == Word.to_nat(6n, lo) : Nat}
  Equal.trans(Nat, In.Int.mod_width.go(64n, 64n, W.cat(6n, 58n, lo, hi)), FoldMod(64n, 6n, lo, In.Int.mod_width.go(64n, 58n, hi)), Word.to_nat(6n, lo),
    mod_width.cat(64n, 6n, 58n, lo, hi),
    fold_mod.pow2(6n, lo, In.Int.mod_width.go(64n, 58n, hi), mod_width.go.lt(64n, 58n, hi, {==})))

def shl_by.comm(+n: Nat, k: Nat, +a: Word(n)) -> {Word.shl(n, Sd.Word.shl_by(n, k, a)) == Sd.Word.shl_by(n, k, Word.shl(n, a)) : Word(n)}:
  match k:
    case 0n: {==}
    case 1n+p: shl_by.comm(n, p, Word.shl(n, a))

def shr_by.comm(+n: Nat, k: Nat, +a: Word(n)) -> {Word.shr(n, Sd.Word.shr_by(n, k, a)) == Sd.Word.shr_by(n, k, Word.shr(n, a)) : Word(n)}:
  match k:
    case 0n: {==}
    case 1n+p: shr_by.comm(n, p, Word.shr(n, a))

def u32.shl.bits(x: U32) -> {H.bits(U32.shl(x)) == Word.shl(32n, H.bits(x)) : Word(32n)}:
  match x:
    case U32{_}: {==}

def u32.shr.bits(x: U32) -> {H.bits(U32.shr(x)) == Word.shr(32n, H.bits(x)) : Word(32n)}:
  match x:
    case U32{_}: {==}

def u32.shln.eq(k: Nat, +a: Word(32n)) -> {H.bits(U32.shln(U32{a}, k)) == Sd.Word.shl_by(32n, k, a) : Word(32n)}:
  match k:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Word(32n), H.bits(U32.shl(U32.shln(U32{a}, p))), Word.shl(32n, Sd.Word.shl_by(32n, p, a)), Sd.Word.shl_by(32n, p, Word.shl(32n, a)),
        Equal.trans(Word(32n), H.bits(U32.shl(U32.shln(U32{a}, p))), Word.shl(32n, H.bits(U32.shln(U32{a}, p))), Word.shl(32n, Sd.Word.shl_by(32n, p, a)),
          u32.shl.bits(U32.shln(U32{a}, p)), Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, z), H.bits(U32.shln(U32{a}, p)), Sd.Word.shl_by(32n, p, a), u32.shln.eq(p, a))),
        shl_by.comm(32n, p, a))

def u32.shrn.eq(k: Nat, +a: Word(32n)) -> {H.bits(U32.shrn(U32{a}, k)) == Sd.Word.shr_by(32n, k, a) : Word(32n)}:
  match k:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Word(32n), H.bits(U32.shr(U32.shrn(U32{a}, p))), Word.shr(32n, Sd.Word.shr_by(32n, p, a)), Sd.Word.shr_by(32n, p, Word.shr(32n, a)),
        Equal.trans(Word(32n), H.bits(U32.shr(U32.shrn(U32{a}, p))), Word.shr(32n, H.bits(U32.shrn(U32{a}, p))), Word.shr(32n, Sd.Word.shr_by(32n, p, a)),
          u32.shr.bits(U32.shrn(U32{a}, p)), Equal.cong(Word(32n), Word(32n), z => Word.shr(32n, z), H.bits(U32.shrn(U32{a}, p)), Sd.Word.shr_by(32n, p, a), u32.shrn.eq(p, a))),
        shr_by.comm(32n, p, a))

def low5.pad32(b: Word(32n)) -> {Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, b)) == Sd.Word.low(5n, 27n, b) : Word(5n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}: {==}

def shift32.cnt(+b: Word(32n)) ->
  {Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, b))) == U32.to_nat(U32.and(U32{b}, 31)) : Nat}:
  +l5 = Sd.Word.low(5n, 27n, b)
  +h27 = Sd.Word.high(5n, 27n, b)
  +er: {Word.and(32n, b, H.bits(31)) == Sd.Word.pad(5n, 27n, l5) : Word(32n)} =
    Equal.trans(Word(32n), Word.and(32n, b, W.cat(5n, 27n, W.ones(5n), Word.zero(27n))),
      W.cat(5n, 27n, l5, Word.zero(27n)), Sd.Word.pad(5n, 27n, l5),
      (%W.cat.eta(5n, 27n, b) : {Word.and(32n, _, W.cat(5n, 27n, W.ones(5n), Word.zero(27n))) == W.cat(5n, 27n, l5, Word.zero(27n)) : Word(32n)};
       W.mask.low(5n, 27n, l5, h27)),
      Equal.sym(Word(32n), Sd.Word.pad(5n, 27n, l5), W.cat(5n, 27n, l5, Word.zero(27n)), W.pad.cat(5n, 27n, l5)))
  Equal.trans(Nat, Word.to_nat(5n, Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, b))), Word.to_nat(5n, l5), Word.to_nat(32n, Word.and(32n, b, H.bits(31))),
    Equal.cong(Word(5n), Nat, z => Word.to_nat(5n, z), Sd.Word.low(5n, 59n, Sd.Word.pad(32n, 32n, b)), l5, low5.pad32(b)),
    Equal.trans(Nat, Word.to_nat(5n, l5), Word.to_nat(32n, Sd.Word.pad(5n, 27n, l5)), Word.to_nat(32n, Word.and(32n, b, H.bits(31))),
      Equal.sym(Nat, Word.to_nat(32n, Sd.Word.pad(5n, 27n, l5)), Word.to_nat(5n, l5), N.to.pad(5n, 27n, l5)),
      Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, z), Sd.Word.pad(5n, 27n, l5), Word.and(32n, b, H.bits(31)),
        Equal.sym(Word(32n), Word.and(32n, b, H.bits(31)), Sd.Word.pad(5n, 27n, l5), er))))

# 4. Opcode simulation (Store.slot, ALU wrappers, all 29 Em.Opcode cases)
# -----------------------------------------------------------------------

# 4.1 PinnedRegs for Slot.reg, Frame.slots bounds, SlotOk, SpillsFit, step.store_slot

def pinned.set_slot_reg(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +d: U32, +v: Word(64n),
  hp: Iv.PinnedRegs(rs, rsp, rbp), +hd: {U32.is_lt(d, 8) == True{} : Bool}) ->
  Iv.PinnedRegs(XE.Regs.set(rs, Ob.Slot.reg(d), v), rsp, rbp):
  Iv.pinned.set_reg_other(rs, rsp, rbp, Ob.Slot.reg(d), v, hp, St.slot_reg.lt16(d, hd),
    St.slot_reg.ne_reserved(d, 4, hd, {==}), St.slot_reg.ne_reserved(d, 5, hd, {==}),
    St.slot_reg.ne_reserved(d, 12, hd, {==}), St.slot_reg.ne_reserved(d, 13, hd, {==}),
    St.slot_reg.ne_reserved(d, 14, hd, {==}), St.slot_reg.ne_reserved(d, 15, hd, {==}))

def SlotOk(+ctx: Ob.Ctx, +d: U32) -> Data:
  Bool.pick(Data, U32.is_lt(d, 8), Unit,
    K.P2({H.carry(Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
    K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
         {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool})))

def SpillsFit(+ctx: Ob.Ctx, +d: U32) -> Data:
  K.P2({H.carry(Ctx.m(ctx), Ctx.sp(ctx)) == False{} : Bool},
  K.P2({U32.is_lt(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), 4294967294) == True{} : Bool},
       {U32.is_le(Ob.Spills.of(d), Ctx.sp(ctx)) == True{} : Bool}))

def word.and.ones(n: Nat, w: Word(n)) -> {Word.and(n, w, W.ones(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, False{}, Word.and(p, t, W.ones(p)), t, word.and.ones(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, True{}, Word.and(p, t, W.ones(p)), t, word.and.ones(p, t))

def u32.round_even.eq(x: U32) ->
  Either<&2, &2, {U32.and(U32.inc(x), 4294967294) == x : U32}, {U32.and(U32.inc(x), 4294967294) == U32.inc(x) : U32}>:
  match x:
    case U32{WCon{False{}, +t}}:
      Inl{Equal.cong(Word(32n), U32, z => U32{z}, WCon{False{}, Word.and(31n, t, W.ones(31n))}, WCon{False{}, t},
        W.con.eq(31n, False{}, Word.and(31n, t, W.ones(31n)), t, word.and.ones(31n, t)))}
    case U32{WCon{True{}, +t}}:
      Inr{Equal.cong(Word(32n), U32, z => U32{z}, WCon{False{}, Word.and(31n, Word.inc(31n, t), W.ones(31n))}, WCon{False{}, Word.inc(31n, t)},
        W.con.eq(31n, False{}, Word.and(31n, Word.inc(31n, t), W.ones(31n)), Word.inc(31n, t), word.and.ones(31n, Word.inc(31n, t))))}

def u32.lt_trans(+a: U32, +b: U32, +c: U32, hab: {U32.is_lt(a, b) == True{} : Bool}, hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, c), Word.cmp(32n, H.bits(a), H.bits(c)), u32.cmp.bits(a, c)) : {Cmp.is_lt(_) == True{} : Bool}
  Iv.cmp.trans.lt_le(32n, H.bits(a), H.bits(b), H.bits(c),
    (%u32.cmp.bits(a, b) : {Cmp.is_lt(_) == True{} : Bool}; hab),
    Iv.cmp.lt.le(Word.cmp(32n, H.bits(b), H.bits(c)), (%u32.cmp.bits(b, c) : {Cmp.is_lt(_) == True{} : Bool}; hbc)))

def u32.lt_le_lt(+a: U32, +b: U32, +c: U32, hab: {U32.is_lt(a, b) == True{} : Bool}, hbc: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, c), Word.cmp(32n, H.bits(a), H.bits(c)), u32.cmp.bits(a, c)) : {Cmp.is_lt(_) == True{} : Bool}
  Iv.cmp.trans.lt_le(32n, H.bits(a), H.bits(b), H.bits(c),
    (%u32.cmp.bits(a, b) : {Cmp.is_lt(_) == True{} : Bool}; hab),
    (%u32.cmp.bits(b, c) : {Cmp.is_le(_) == True{} : Bool}; hbc))

def u32.le_lt_lt(+a: U32, +b: U32, +c: U32, hab: {U32.is_le(a, b) == True{} : Bool}, hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, c), Word.cmp(32n, H.bits(a), H.bits(c)), u32.cmp.bits(a, c)) : {Cmp.is_lt(_) == True{} : Bool}
  XMm.cmp.trans.le_lt(32n, H.bits(a), H.bits(b), H.bits(c),
    (%u32.cmp.bits(a, b) : {Cmp.is_le(_) == True{} : Bool}; hab),
    (%u32.cmp.bits(b, c) : {Cmp.is_lt(_) == True{} : Bool}; hbc))

def p2.fst(-A: Data, -B: Data, p: K.P2(A, B)) -> A:
  (a, _) = p
  a

def p2.snd(-A: Data, -B: Data, p: K.P2(A, B)) -> B:
  (_, b) = p
  b

def word.to.fits(w: Nat, x: Word(w)) -> {N.fits(w, N.to(w, x)) == True{} : Bool}:
  match w x:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: Q.fits.bit(False{}, N.to(p, t), p, word.to.fits(p, t))
    case 1n++p WCon{True{}, +t}: Q.fits.bit(True{}, N.to(p, t), p, word.to.fits(p, t))

def u32.to_nat.fits(+x: U32) -> {N.fits(32n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(x), N.to(32n, H.bits(x)), u32.to_nat.bits(x)) : {N.fits(32n, _) == True{} : Bool}
  word.to.fits(32n, H.bits(x))

def u32.from_to_nat(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(N.to(32n, H.bits(a))), a,
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), N.to(32n, H.bits(a)), u32.to_nat.bits(a)),
    u32.from_to(a))

def u32.from_nat.lt_u32(+hn: Nat, +a: U32, hlt: {Nat.is_lt(hn, U32.to_nat(a)) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(hn), a) == True{} : Bool}:
  %u32.from_to_nat(a) : {U32.is_lt(U32.from_nat(hn), _) == True{} : Bool}
  u32.from_nat.lt(hn, U32.to_nat(a), hlt, u32.to_nat.fits(a))

def u32.lt_inc(+x: U32, hlt: {U32.is_lt(x, 4294967295) == True{} : Bool}) -> {U32.is_lt(x, U32.inc(x)) == True{} : Bool}:
  match x:
    case U32{+w}:
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(32n, w, Word.inc(32n, w)), LT{},
        XMm.word.lt.inc(32n, w, XMm.word.lt_ones.not_full(32n, w, hlt)))

def frame_slots.bounds.go(+x: U32, +hlt: {U32.is_lt(x, 4294967294) == True{} : Bool},
  er: Either<&2, &2, {U32.and(U32.inc(x), 4294967294) == x : U32}, {U32.and(U32.inc(x), 4294967294) == U32.inc(x) : U32}>) ->
  K.P2({U32.is_le(x, U32.and(U32.inc(x), 4294967294)) == True{} : Bool},
       {U32.is_lt(U32.and(U32.inc(x), 4294967294), 4294967295) == True{} : Bool}):
  match er:
    case Inl{+e}:
      ((%Equal.sym(U32, U32.and(U32.inc(x), 4294967294), x, e) : {U32.is_le(x, _) == True{} : Bool}; u32.le.refl(x)),
       (%Equal.sym(U32, U32.and(U32.inc(x), 4294967294), x, e) : {U32.is_lt(_, 4294967295) == True{} : Bool}; u32.lt_trans(x, 4294967294, 4294967295, hlt, {==})))
    case Inr{+e}:
      +hx2 = u32.lt_trans(x, 4294967294, 4294967295, hlt, {==})
      ((%Equal.sym(U32, U32.and(U32.inc(x), 4294967294), U32.inc(x), e) : {U32.is_le(x, _) == True{} : Bool}; Iv.cmp.lt.le(U32.cmp(x, U32.inc(x)), u32.lt_inc(x, hx2))),
       (%Equal.sym(U32, U32.and(U32.inc(x), 4294967294), U32.inc(x), e) : {U32.is_lt(_, 4294967295) == True{} : Bool}; XMm.u32.lt.inc_lt(x, 4294967294, hlt, {==})))

def frame_slots.bounds(+ctx: Ob.Ctx, hlt: {U32.is_lt(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), 4294967294) == True{} : Bool}) ->
  K.P2({U32.is_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
       {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}):
  match ctx:
    case Ob.Ctx{+m, +sp}:
      frame_slots.bounds.go(U32.add(m, sp), hlt, u32.round_even.eq(U32.add(m, sp)))

def u32.carry.le(+m: U32, +a: U32, +b: U32, hab: {U32.is_le(a, b) == True{} : Bool}, hnc: {H.carry(m, b) == False{} : Bool}) ->
  {H.carry(m, a) == False{} : Bool}:
  +hfit_b = u32.add.fits(m, b, hnc)
  +hle_n: {Nat.is_le(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))) == True{} : Bool} =
    (%u32.to_nat.bits(b) : {Nat.is_le(N.to(32n, H.bits(a)), _) == True{} : Bool};
     %u32.to_nat.bits(a) : {Nat.is_le(_, U32.to_nat(b)) == True{} : Bool}; Q.le.nat(a, b, hab))
  +hfit_a = N.fits.le(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a))), Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(b))),
    K.le.mono(N.to(32n, H.bits(m)), N.to(32n, H.bits(a)), N.to(32n, H.bits(b)), hle_n), hfit_b)
  +h1 = U.carry(N.to(32n, H.bits(m)), N.to(32n, H.bits(a)), A.fits.to(32n, H.bits(m)), A.fits.to(32n, H.bits(a)))
  +h2: {H.carry(m, a) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a))))) : Bool} =
    (%u32.from_to(a) : {H.carry(m, _) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a))))) : Bool};
     %u32.from_to(m) : {H.carry(_, U.U(N.to(32n, H.bits(a)))) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a))))) : Bool}; h1)
  %Equal.sym(Bool, H.carry(m, a), Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a))))), h2) : {_ == False{} : Bool}
  %Equal.sym(Bool, N.fits(32n, Nat.add(N.to(32n, H.bits(m)), N.to(32n, H.bits(a)))), True{}, hfit_a) : {Bool.not(_) == False{} : Bool}
  {==}

def u32.inc.le_of_lt(+a: U32, +b: U32, hab: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      +hlt_n = Q.lt.nat(U32{wa}, U32{wb}, hab)
      +hle_n = nat.lt.le_succ(N.to(32n, wa), N.to(32n, wb), (%u32.to_nat.bits(U32{wb}) : {Nat.is_lt(N.to(32n, wa), _) == True{} : Bool}; %u32.to_nat.bits(U32{wa}) : {Nat.is_lt(_, U32.to_nat(U32{wb})) == True{} : Bool}; hlt_n))
      +hfit_b = word.to.fits(32n, wb)
      +hfit_a1 = N.fits.le(32n, 1n+N.to(32n, wa), N.to(32n, wb), hle_n, hfit_b)
      +einc: {Word.inc(32n, wa) == N.from(32n, 1n+N.to(32n, wa)) : Word(32n)} =
        Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z), wa, N.from(32n, N.to(32n, wa)),
          Equal.sym(Word(32n), N.from(32n, N.to(32n, wa)), wa, Q.inc.to(32n, wa)))
      %Equal.sym(Word(32n), Word.inc(32n, wa), N.from(32n, 1n+N.to(32n, wa)), einc) : {Cmp.is_le(Word.cmp(32n, _, wb)) == True{} : Bool}
      %Q.inc.to(32n, wb) : {Cmp.is_le(Word.cmp(32n, N.from(32n, 1n+N.to(32n, wa)), _)) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, 1n+N.to(32n, wa)), N.from(32n, N.to(32n, wb))), Nat.cmp(1n+N.to(32n, wa), N.to(32n, wb)), Q.cmp(32n, 1n+N.to(32n, wa), N.to(32n, wb), hfit_a1, hfit_b)) : {Cmp.is_le(_) == True{} : Bool}
      hle_n

def spills_fit.slot.ctx(ctx: Ob.Ctx, +j: U32,
  hinc_le: {U32.is_le(U32.inc(U32.add(Ctx.m(ctx), U32.sub(j, 8))), U32.add(Ctx.m(ctx), Ctx.sp(ctx))) == True{} : Bool},
  hfs_ge: {U32.is_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool}) ->
  {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}:
  match ctx:
    case Ob.Ctx{+m, +sp}: u32.le.trans(U32.inc(U32.add(m, U32.sub(j, 8))), U32.add(m, sp), Ob.Frame.slots(Ob.Ctx{m, sp}), hinc_le, hfs_ge)

def spills_fit.slot.if(lt8: Bool, +ctx: Ob.Ctx, +d: U32, +j: U32, +hlt: {U32.is_lt(j, 8) == lt8 : Bool},
  +hjd: {U32.is_lt(j, d) == True{} : Bool}, hsf: SpillsFit(ctx, d)) -> SlotOk(ctx, j):
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), True{}, hlt) :
        Bool.pick(Data, _, Unit, K.P2({H.carry(Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool})))
      Unit{}
    case False{}:
      (+hnc, (+hlt_ms, hsp_le)) = hsf
      +h8j = u32.not_lt.le.go(U32.cmp(j, 8), j, 8, {==}, hlt)
      +h8d: {U32.is_lt(8, d) == True{} : Bool} = u32.le_lt_lt(8, j, d, h8j, hjd)
      +hd8_le: {U32.is_le(U32.sub(d, 8), Ctx.sp(ctx)) == True{} : Bool} =
        (%h8d : {U32.is_le(Ob.If.u32(_, u => U32.sub(d, 8), u => 0), Ctx.sp(ctx)) == True{} : Bool}; hsp_le)
      +hj8_lt_d8 = u32.sub.lt_both(j, d, 8, h8j, hjd)
      +hj8_lt_sp = u32.lt_le_lt(U32.sub(j, 8), U32.sub(d, 8), Ctx.sp(ctx), hj8_lt_d8, hd8_le)
      +hnc_j = u32.carry.le(Ctx.m(ctx), U32.sub(j, 8), Ctx.sp(ctx), Iv.cmp.lt.le(U32.cmp(U32.sub(j, 8), Ctx.sp(ctx)), hj8_lt_sp), hnc)
      +hadd_lt = u32.add.lt_r(Ctx.m(ctx), U32.sub(j, 8), Ctx.sp(ctx), hj8_lt_sp, hnc)
      +hadd_lt_max = u32.lt_trans(U32.add(Ctx.m(ctx), U32.sub(j, 8)), U32.add(Ctx.m(ctx), Ctx.sp(ctx)), 4294967295, hadd_lt, u32.lt_trans(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), 4294967294, 4294967295, hlt_ms, {==}))
      +hinc_le = u32.inc.le_of_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), U32.add(Ctx.m(ctx), Ctx.sp(ctx)), hadd_lt)
      +hfs_ge = p2.fst({U32.is_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
        {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}, frame_slots.bounds(ctx, hlt_ms))
      +hsp_le_fs = spills_fit.slot.ctx(ctx, j, hinc_le, hfs_ge)
      %Equal.sym(Bool, U32.is_lt(j, 8), False{}, hlt) :
        Bool.pick(Data, _, Unit, K.P2({H.carry(Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool})))
      (hnc_j, (hadd_lt_max, hsp_le_fs))

def spills_fit.slot(+ctx: Ob.Ctx, +d: U32, +j: U32, hjd: {U32.is_lt(j, d) == True{} : Bool}, hsf: SpillsFit(ctx, d)) -> SlotOk(ctx, j):
  spills_fit.slot.if(U32.is_lt(j, 8), ctx, d, j, {==}, hjd, hsf)

def above_spill.of_slot.go(lt8: Bool, +rbp: Word(64n), +ctx: Ob.Ctx, +a: U32, +j: U32,
  +hlt: {U32.is_lt(j, 8) == lt8 : Bool}, hja: {U32.is_lt(j, a) == True{} : Bool},
  hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hnc: {H.carry(Ctx.m(ctx), U32.sub(a, 8)) == False{} : Bool},
  hlt_max: {U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(a, 8)), 4294967295) == True{} : Bool}) ->
  Bool.pick(Data, U32.is_lt(j, 8), Unit, {XW.U64.lt_u(Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool}):
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), True{}, hlt) :
        Bool.pick(Data, _, Unit, {XW.U64.lt_u(Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool})
      Unit{}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), False{}, hlt) :
        Bool.pick(Data, _, Unit, {XW.U64.lt_u(Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool})
      slot_addr.lt_of_gt(rbp, Ob.Spill.slot(ctx, j), Ob.Spill.slot(ctx, a), hhi,
        spill_slot.mono(ctx, j, a, hlt, hja, hnc, hlt_max))

def above_spill.of_slot(+rbp: Word(64n), +ctx: Ob.Ctx, +a: U32, stk: List<&2, Sx.Wasm.Value>,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hnc: {H.carry(Ctx.m(ctx), U32.sub(a, 8)) == False{} : Bool},
  +hlt_max: {U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(a, 8)), 4294967295) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(a)) == True{} : Bool}) ->
  AboveSpill(Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)), rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      +hn = List.length(&2, Sx.Wasm.Value, rest)
      +hja = u32.from_nat.lt_u32(hn, a, nat.le_succ.lt(hn, U32.to_nat(a), hlen))
      (above_spill.of_slot.go(U32.is_lt(U32.from_nat(hn), 8), rbp, ctx, a, U32.from_nat(hn), {==}, hja, hhi, hnc, hlt_max),
       above_spill.of_slot(rbp, ctx, a, rest, hhi, hnc, hlt_max, K.lt.weak(hn, U32.to_nat(a), nat.le_succ.lt(hn, U32.to_nat(a), hlen))))

def above_spill.of_lt_rsp.go(lt8: Bool, +b: Word(64n), +rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, +j: U32,
  +hlt: {U32.is_lt(j, 8) == lt8 : Bool}, +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +ersp: {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)},
  +hb: {XW.U64.lt_u(b, rsp) == True{} : Bool}, +hsj: SlotOk(ctx, j)) ->
  Bool.pick(Data, U32.is_lt(j, 8), Unit, {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool}):
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), True{}, hlt) : Bool.pick(Data, _, Unit, {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool})
      Unit{}
    case False{}:
      +hsj_f: K.P2({H.carry(Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool})) =
        (%hlt : Bool.pick(Data, _, Unit, K.P2({H.carry(Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}))); hsj)
      +hle_fs = p2.snd({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
        {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool},
        p2.snd({H.carry(Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}), hsj_f))
      +hge_rsp: {XW.U64.le_u(rsp, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool} =
        (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {XW.U64.le_u(_, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool};
         slot_addr.le_of_ge(rbp, Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx), hhi, hle_fs))
      %Equal.sym(Bool, U32.is_lt(j, 8), False{}, hlt) : Bool.pick(Data, _, Unit, {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == True{} : Bool})
      Iv.cmp.trans.lt_le(64n, b, rsp, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)), hb, hge_rsp)

def above_spill.of_lt_rsp(+b: Word(64n), +rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, +d: U32, stk: List<&2, Sx.Wasm.Value>,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +ersp: {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)},
  +hb: {XW.U64.lt_u(b, rsp) == True{} : Bool}, +hsf: SpillsFit(ctx, d),
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool}) ->
  AboveSpill(b, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      +hn = List.length(&2, Sx.Wasm.Value, rest)
      +hjd = u32.from_nat.lt_u32(hn, d, nat.le_succ.lt(hn, U32.to_nat(d), hlen))
      (above_spill.of_lt_rsp.go(U32.is_lt(U32.from_nat(hn), 8), b, rbp, rsp, ctx, U32.from_nat(hn), {==}, hhi, ersp, hb, spills_fit.slot(ctx, d, U32.from_nat(hn), hjd, hsf)),
       above_spill.of_lt_rsp(b, rbp, rsp, ctx, d, rest, hhi, ersp, hb, hsf, K.lt.weak(hn, U32.to_nat(d), nat.le_succ.lt(hn, U32.to_nat(d), hlen))))

def word.add1.is_inc(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, W.adc.zero(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), word.add1.is_inc(p, t))

def word.out1.is_full(n: Nat, a: Word(n)) -> {W.out(n, a, Word.zero(n), False{}, True{}) == N.full(n, a) : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: Iv.out.zero.f(p, t)
    case 1n++p WCon{True{}, +t}: word.out1.is_full(p, t)

def word.add1.w32(ws: Word(32n)) -> {Word.add(32n, ws, WCon{True{}, Word.zero(31n)}) == Word.inc(32n, ws) : Word(32n)}:
  match ws:
    case WCon{False{}, +t}: W.con.eq(31n, True{}, Word.adc(31n, t, Word.zero(31n), False{}, False{}), t, W.adc.zero(31n, t))
    case WCon{True{}, +t}: W.con.eq(31n, False{}, Word.adc(31n, t, Word.zero(31n), False{}, True{}), Word.inc(31n, t), word.add1.is_inc(31n, t))

def word.out1.w32(ws: Word(32n), hnf: {N.full(32n, ws) == False{} : Bool}) ->
  {W.out(32n, ws, WCon{True{}, Word.zero(31n)}, False{}, False{}) == False{} : Bool}:
  match ws:
    case WCon{False{}, +t}: Iv.out.zero.f(31n, t)
    case WCon{True{}, +t}:
      Equal.trans(Bool, W.out(31n, t, Word.zero(31n), False{}, True{}), N.full(31n, t), False{}, word.out1.is_full(31n, t), hnf)

def word.add.cat_inc32(+ws: Word(32n), hnf: {N.full(32n, ws) == False{} : Bool}) ->
  {Word.add(61n, W.cat(32n, 29n, ws, Word.zero(29n)), W.cat(32n, 29n, WCon{True{}, Word.zero(31n)}, Word.zero(29n))) ==
   W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n)) : Word(61n)}:
  +e1 = word.add1.w32(ws)
  +eo = word.out1.w32(ws, hnf)
  Equal.trans(Word(61n),
    Word.add(61n, W.cat(32n, 29n, ws, Word.zero(29n)), W.cat(32n, 29n, WCon{True{}, Word.zero(31n)}, Word.zero(29n))),
    W.cat(32n, 29n, Word.add(32n, ws, WCon{True{}, Word.zero(31n)}), Word.adc(29n, Word.zero(29n), Word.zero(29n), False{}, W.out(32n, ws, WCon{True{}, Word.zero(31n)}, False{}, False{}))),
    W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n)),
    W.adc.cat(32n, 29n, ws, WCon{True{}, Word.zero(31n)}, Word.zero(29n), Word.zero(29n), False{}, False{}),
    (%Equal.sym(Word(32n), Word.add(32n, ws, WCon{True{}, Word.zero(31n)}), Word.inc(32n, ws), e1) :
       {W.cat(32n, 29n, _, Word.adc(29n, Word.zero(29n), Word.zero(29n), False{}, W.out(32n, ws, WCon{True{}, Word.zero(31n)}, False{}, False{}))) == W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n)) : Word(61n)};
     %Equal.sym(Bool, W.out(32n, ws, WCon{True{}, Word.zero(31n)}, False{}, False{}), False{}, eo) :
       {W.cat(32n, 29n, Word.inc(32n, ws), Word.adc(29n, Word.zero(29n), Word.zero(29n), False{}, _)) == W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n)) : Word(61n)}; {==}))

def slot_off.inc(+s: U32, hlt: {U32.is_lt(s, 4294967295) == True{} : Bool}) ->
  {Word.add(64n, SlotOff(s), H.W64(0, 8)) == SlotOff(U32.inc(s)) : Word(64n)}:
  match s:
    case U32{+ws}:
      +hnf = XMm.word.lt_ones.not_full(32n, ws, hlt)
      %Equal.sym(Word(64n), SlotOff(U32{ws}), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, ws, Word.zero(29n))), slot_off.cat(ws)) :
        {Word.add(64n, _, H.W64(0, 8)) == SlotOff(U32.inc(U32{ws})) : Word(64n)}
      %Equal.sym(Word(64n), SlotOff(U32.inc(U32{ws})), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n))), slot_off.cat(Word.inc(32n, ws))) :
        {Word.add(64n, W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, ws, Word.zero(29n))), H.W64(0, 8)) == _ : Word(64n)}
      Equal.cong(Word(61n), Word(64n), z => W.cat(3n, 61n, Word.zero(3n), z),
        Word.add(61n, W.cat(32n, 29n, ws, Word.zero(29n)), W.cat(32n, 29n, WCon{True{}, Word.zero(31n)}, Word.zero(29n))),
        W.cat(32n, 29n, Word.inc(32n, ws), Word.zero(29n)),
        word.add.cat_inc32(ws, hnf))

def nat.sub.sub_add(a: Nat, b: Nat, c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: nat.sub.sub_add(p, q, c)

def word.to.inj(+n: Nat, +a: Word(n), +b: Word(n), h: {N.to(n, a) == N.to(n, b) : Nat}) -> {a == b : Word(n)}:
  Equal.trans(Word(n), a, N.from(n, N.to(n, a)), b,
    Equal.sym(Word(n), N.from(n, N.to(n, a)), a, Q.inc.to(n, a)),
    Equal.trans(Word(n), N.from(n, N.to(n, a)), N.from(n, N.to(n, b)), b,
      Equal.cong(Nat, Word(n), z => N.from(n, z), N.to(n, a), N.to(n, b), h),
      Q.inc.to(n, b)))

def slot_off.to_nat(+s: U32) -> {N.to(64n, SlotOff(s)) == Nat.double(Nat.double(Nat.double(N.to(32n, H.bits(s))))) : Nat}:
  match s:
    case U32{+ws}:
      Equal.trans(Nat, N.to(64n, SlotOff(U32{ws})),
        N.to(64n, W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, ws, Word.zero(29n)))),
        Nat.double(Nat.double(Nat.double(N.to(32n, ws)))),
        Equal.cong(Word(64n), Nat, z => N.to(64n, z), SlotOff(U32{ws}), W.cat(3n, 61n, Word.zero(3n), W.cat(32n, 29n, ws, Word.zero(29n))), slot_off.cat(ws)),
        Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Nat.double(z))),
          N.to(61n, W.cat(32n, 29n, ws, Word.zero(29n))), N.to(32n, ws),
          Equal.trans(Nat, N.to(61n, W.cat(32n, 29n, ws, Word.zero(29n))), N.to(61n, Sd.Word.pad(32n, 29n, ws)), N.to(32n, ws),
            Equal.cong(Word(61n), Nat, z => N.to(61n, z), W.cat(32n, 29n, ws, Word.zero(29n)), Sd.Word.pad(32n, 29n, ws),
              Equal.sym(Word(61n), Sd.Word.pad(32n, 29n, ws), W.cat(32n, 29n, ws, Word.zero(29n)), W.pad.cat(32n, 29n, ws))),
            N.to.pad(32n, 29n, ws))))

def word.inc.to_nat(n: Nat, w: Word(n), hnf: {N.full(n, w) == False{} : Bool}) ->
  {N.to(n, Word.inc(n, w)) == 1n+N.to(n, w) : Nat}:
  match n w:
    case 0n WNil{}: K.ft({0n == 1n : Nat}, hnf)
    case 1n++p WCon{False{}, +t}: {==}
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, z => Nat.double(z), N.to(p, Word.inc(p, t)), 1n+N.to(p, t), word.inc.to_nat(p, t, hnf))

def slot_off.inc.to_nat(+s: U32, hlt: {U32.is_lt(s, 4294967295) == True{} : Bool}) ->
  {N.to(64n, SlotOff(U32.inc(s))) == Nat.add(N.to(64n, SlotOff(s)), 8n) : Nat}:
  match s:
    case U32{+ws}:
      +hnf = XMm.word.lt_ones.not_full(32n, ws, hlt)
      +einc = word.inc.to_nat(32n, ws, hnf)
      +k = N.to(32n, ws)
      Equal.trans(Nat, N.to(64n, SlotOff(U32.inc(U32{ws}))),
        Nat.double(Nat.double(Nat.double(1n+k))),
        Nat.add(N.to(64n, SlotOff(U32{ws})), 8n),
        Equal.trans(Nat, N.to(64n, SlotOff(U32.inc(U32{ws}))),
          Nat.double(Nat.double(Nat.double(N.to(32n, Word.inc(32n, ws))))),
          Nat.double(Nat.double(Nat.double(1n+k))),
          slot_off.to_nat(U32.inc(U32{ws})),
          Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Nat.double(z))), N.to(32n, Word.inc(32n, ws)), 1n+k, einc)),
        Equal.trans(Nat, 8n+Nat.double(Nat.double(Nat.double(k))),
          Nat.add(Nat.double(Nat.double(Nat.double(k))), 8n),
          Nat.add(N.to(64n, SlotOff(U32{ws})), 8n),
          K.add.comm(8n, Nat.double(Nat.double(Nat.double(k)))),
          Equal.cong(Nat, Nat, z => Nat.add(z, 8n), Nat.double(Nat.double(Nat.double(k))), N.to(64n, SlotOff(U32{ws})),
            Equal.sym(Nat, N.to(64n, SlotOff(U32{ws})), Nat.double(Nat.double(Nat.double(k))), slot_off.to_nat(U32{ws})))))

def slot_addr.sub8(+rbp: Word(64n), +s: U32,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hlt: {U32.is_lt(s, 4294967295) == True{} : Bool}) ->
  {Word.sub(64n, Iv.SlotAddr(rbp, s), H.W64(0, 8)) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)}:
  +hs_le = slot_off.lt_rbp(rbp, s, hhi)
  +hs1_le = slot_off.lt_rbp(rbp, U32.inc(s), hhi)
  +h8_le: {Cmp.is_le(Word.cmp(64n, H.W64(0, 8), Iv.SlotAddr(rbp, s))) == True{} : Bool} =
    XMm.u64.le.of_hi_lt(H.W64(0, 8), Iv.SlotAddr(rbp, s),
      u32.lt_le_lt(0, 28673, St.Hi(Iv.SlotAddr(rbp, s)), {==}, u32.ge.to_le(St.Hi(Iv.SlotAddr(rbp, s)), 28673, slot_addr.hi_ge(rbp, s, hhi))))
  +e_so = slot_off.inc.to_nat(s, hlt)
  word.to.inj(64n, Word.sub(64n, Iv.SlotAddr(rbp, s), H.W64(0, 8)), Iv.SlotAddr(rbp, U32.inc(s)),
    Equal.trans(Nat, N.to(64n, Word.sub(64n, Iv.SlotAddr(rbp, s), H.W64(0, 8))),
      Nat.sub(Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(s))), 8n), N.to(64n, Iv.SlotAddr(rbp, U32.inc(s))),
      Equal.trans(Nat, N.to(64n, Word.sub(64n, Iv.SlotAddr(rbp, s), H.W64(0, 8))),
        Nat.sub(N.to(64n, Iv.SlotAddr(rbp, s)), 8n), Nat.sub(Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(s))), 8n),
        word.to_sub(64n, Iv.SlotAddr(rbp, s), H.W64(0, 8), h8_le),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 8n), N.to(64n, Iv.SlotAddr(rbp, s)), Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(s))),
          word.to_sub(64n, rbp, SlotOff(s), hs_le))),
      Equal.trans(Nat, Nat.sub(Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(s))), 8n),
        Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(U32.inc(s)))), N.to(64n, Iv.SlotAddr(rbp, U32.inc(s))),
        Equal.trans(Nat, Nat.sub(Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(s))), 8n),
          Nat.sub(N.to(64n, rbp), Nat.add(N.to(64n, SlotOff(s)), 8n)), Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(U32.inc(s)))),
          nat.sub.sub_add(N.to(64n, rbp), N.to(64n, SlotOff(s)), 8n),
          Equal.cong(Nat, Nat, z => Nat.sub(N.to(64n, rbp), z), Nat.add(N.to(64n, SlotOff(s)), 8n), N.to(64n, SlotOff(U32.inc(s))),
            Equal.sym(Nat, N.to(64n, SlotOff(U32.inc(s))), Nat.add(N.to(64n, SlotOff(s)), 8n), e_so))),
        Equal.sym(Nat, N.to(64n, Iv.SlotAddr(rbp, U32.inc(s))), Nat.sub(N.to(64n, rbp), N.to(64n, SlotOff(U32.inc(s)))),
          word.to_sub(64n, rbp, SlotOff(U32.inc(s)), hs1_le)))))

def rsp_sub8.le_m1(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  ersp: {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)},
  hnc: {H.carry(Ctx.m(ctx), Ctx.sp(ctx)) == False{} : Bool},
  hlt_ms: {U32.is_lt(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), 4294967294) == True{} : Bool}) ->
  {XW.U64.le_u(Word.sub(64n, rsp, H.W64(0, 8)), Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) == True{} : Bool}:
  +hb = frame_slots.bounds(ctx, hlt_ms)
  +hfs_ge = p2.fst({U32.is_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
    {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}, hb)
  +hfs_lt = p2.snd({U32.is_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
    {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}, hb)
  +hm_le_ms = u32.ge.to_le(U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ctx.m(ctx), XMm.u32.add.ge_l(Ctx.m(ctx), Ctx.sp(ctx), hnc))
  +hm_le_fs = u32.le.trans(Ctx.m(ctx), U32.add(Ctx.m(ctx), Ctx.sp(ctx)), Ob.Frame.slots(ctx), hm_le_ms, hfs_ge)
  +hm1_le = spill_slot.ge_m1.go(U32.cmp(Ctx.m(ctx), Ob.Frame.slots(ctx)), Ctx.m(ctx), Ob.Frame.slots(ctx), {==}, hm_le_fs, hfs_lt)
  %Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) :
    {XW.U64.le_u(Word.sub(64n, _, H.W64(0, 8)), Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) == True{} : Bool}
  %Equal.sym(Word(64n), Word.sub(64n, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), H.W64(0, 8)), Iv.SlotAddr(rbp, U32.inc(Ob.Frame.slots(ctx))), slot_addr.sub8(rbp, Ob.Frame.slots(ctx), hhi, hfs_lt)) :
    {XW.U64.le_u(_, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) == True{} : Bool}
  slot_addr.le_of_ge(rbp, U32.inc(Ctx.m(ctx)), U32.inc(Ob.Frame.slots(ctx)), hhi, hm1_le)

# step.store_slot: unified Store.slot lemma (d < 8 => mov64; d >= 8 => store_rbp)
def store_rbp.steps.le2.go(b: Bool) -> {Nat.is_le(Bool.pick(Nat, b, 1n, 2n), 2n) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def step.store_slot.if(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +src: U32, +rsp: Word(64n), +rbp: Word(64n),
  +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value,
  +hlt: {U32.is_lt(d, 8) == lt8 : Bool}, +hs: {U32.is_lt(src, 16) == True{} : Bool},
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)) == d : U32},
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  +ev: {XE.Regs.get(rs, src) == St.Val64(v) : Word(64n)},
  +hfs: FrameStack(rbp, rsp, ctx), +hok: SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
         Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}))))))>>>:
  match lt8:
    case True{}:
      +rip = XE.Regs.rip(rs)
      +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(Ob.Slot.reg(d), src, o), Xe.pure.mov64(Ob.Slot.reg(d), src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip) =
        (%hlt : Mc.CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1), o),
           Xe.pure.if(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1), Xe.pure.mov64(Ob.Slot.reg(d), src), Xe.pure.store_rbp(src, Ob.Spill.slot(ctx, d)))),
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip); hc)
      +st = Mc.step.mov64(e, rs, xbytes, bits, Ob.Slot.reg(d), src, St.slot_reg.lt16(d, hlt), hs, cs, hc1)
      +er = mov64.regs.eq.if(U32.is_eq(Ob.Slot.reg(d), src), rs, Ob.Slot.reg(d), src, {==}, St.slot_reg.lt16(d, hlt))
      +el = len.mov64(Ob.Slot.reg(d), src)
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), Ob.Slot.reg(d), XE.Regs.get(rs, src))
      +st2: XSt.Steps(Mc.Mov64.steps(Ob.Slot.reg(d), src), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)) =
        (%er : XSt.Steps(Mc.Mov64.steps(Ob.Slot.reg(d), src), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, _, xbytes, bits)); st)
      +erip: {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src))))),
          Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src))),
          St.regs.rip.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), Ob.Slot.reg(d), XE.Regs.get(rs, src), St.slot_reg.lt16(d, hlt)),
          Mc.regs.rip.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))))
      +hp2 = pinned.set_slot_reg(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), rsp, rbp, d, XE.Regs.get(rs, src),
        Iv.pinned.set_rip(rs, rsp, rbp, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src))), hp), hlt)
      +hstk_rest: Iv.StackRel(rs2, xbytes, rbp, ctx, stk) =
        (%u32.from_to_nat(d) : Iv.StackRel(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), Ob.Slot.reg(_), XE.Regs.get(rs, src)), xbytes, rbp, ctx, stk);
         stack_rel.set_slot_ge(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), xbytes, rbp, ctx, stk, U32.to_nat(d), XE.Regs.get(rs, src),
           (%Equal.sym(U32, U32.from_nat(U32.to_nat(d)), d, u32.from_to_nat(d)) : {U32.is_lt(_, 8) == True{} : Bool}; hlt), hlen, u32.to_nat.fits(d),
           stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src))), hstk)))
      +htop: {Iv.SlotVal(rs2, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk))) == St.Val64(v) : Word(64n)} =
        (%Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)), d, ed) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(v) : Word(64n)};
         %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) == St.Val64(v) : Word(64n)};
         Equal.trans(Word(64n), XE.Regs.get(rs2, Ob.Slot.reg(d)), XE.Regs.get(rs, src), St.Val64(v),
           St.regs.get.set.eq(XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(Mov64.len(Ob.Slot.reg(d), src)))), Ob.Slot.reg(d), XE.Regs.get(rs, src), St.slot_reg.lt16(d, hlt)), ev))
      +erip_f: {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)} =
        (%Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
           {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n),
             Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1), o),
               Xe.pure.if(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1), Xe.pure.mov64(Ob.Slot.reg(d), src), Xe.pure.store_rbp(src, Ob.Spill.slot(ctx, d))))))) : Word(64n)};
         %Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov64(Ob.Slot.reg(d), src, o), Xe.pure.mov64(Ob.Slot.reg(d), src))), Mov64.len(Ob.Slot.reg(d), src), el) :
           {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(_)) : Word(64n)}; erip)
      (Mc.Mov64.steps(Ob.Slot.reg(d), src), (rs2, (xbytes,
        (mov64.steps.le2.go(U32.is_eq(Ob.Slot.reg(d), src)),
         (st2, (erip_f, (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))), (htop, hstk_rest)))))))))
    case False{}:
      (+hal, (+hhi, (+hle, ersp))) = hfs
      (_, (+erbp, _)) = hp
      +rip = XE.Regs.rip(rs)
      +slot = Ob.Spill.slot(ctx, d)
      +hok_f: K.P2({H.carry(Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(slot, Ob.Frame.slots(ctx)) == True{} : Bool})) =
        (%hlt : Bool.pick(Data, _, Unit, K.P2({H.carry(Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(slot, Ob.Frame.slots(ctx)) == True{} : Bool}))); hok)
      +hnc = p2.fst({H.carry(Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(slot, Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f)
      +hlt_max = p2.fst({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
        {U32.is_le(slot, Ob.Frame.slots(ctx)) == True{} : Bool},
        p2.snd({H.carry(Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(slot, Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f))
      +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip) =
        (%hlt : Mc.CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, slot, o1), Xe.pure.mov64(Ob.Slot.reg(d), src), Xe.pure.store_rbp(src, slot))),
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip); hc)
      +hcan = vmas.can.stack(e, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 8, False{}, True{},
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : Iv.StackRange(Iv.SlotAddr(_, slot)); slot_addr.stack_range(rbp, slot, hhi, hle)), {==})
      +st = Mc.step.store_rbp(e, rs, xbytes, bits, src, slot, hs, hcan, cs, hc1)
      +rs2 = Mc.StoreRbp.regs(rs, src, slot)
      +addr = Iv.SlotAddr(rbp, slot)
      +xb2 = St.Bytes.store64(xbytes, addr, XE.Regs.get(rs, src))
      +st2: XSt.Steps(Mc.StoreRbp.steps(slot), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)) =
        (%erbp : XSt.Steps(Mc.StoreRbp.steps(slot), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, Iv.SlotAddr(_, slot), XE.Regs.get(rs, src)), bits)); st)
      +erip_f: {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)} =
        (%Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
           {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n),
             Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, slot, o1), o),
               Xe.pure.if(_, o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, slot, o1), Xe.pure.mov64(Ob.Slot.reg(d), src), Xe.pure.store_rbp(src, slot)))))) : Word(64n)};
         %Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot))), Mc.LoadRbp.len(slot), len.store_rbp(src, slot)) :
           {XE.Regs.rip(rs2) == Word.add(64n, rip, XW.U64.from_nat(_)) : Word(64n)};
         store_rbp.regs.rip(rs, src, slot))
      +hp2 = store_rbp.regs.pinned(rs, rsp, rbp, src, slot, hp)
      +hle_self: {XW.U64.le_u(addr, addr) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(64n, addr, addr), EQ{}, W.cmp.same(64n, addr)) : {Cmp.is_le(_) == True{} : Bool}; {==})
      +hbel_addr = below.store(xbytes, xbytes, addr, addr, XE.Regs.get(rs, src), below.refl(xbytes, addr),
        Iv.slot_addr.aligned8(rbp, slot, hal), slot_addr.stack_range(rbp, slot, hhi, hle), hle_self)
      +hbel_m1 = below.widen(xbytes, xb2, addr, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx))),
        slot_addr.le_of_ge(rbp, U32.inc(Ctx.m(ctx)), slot, hhi, spill_slot.ge_m1(ctx, d, hnc, hlt_max)), hbel_addr)
      +hstk_rest = store_rbp.regs.stack_rel(rs, xb2, rbp, ctx, src, slot, stk,
        stack_rel.below(rs, xbytes, xb2, rbp, ctx, stk, addr, hal,
          above_spill.of_slot(rbp, ctx, d, stk, hhi, hnc, hlt_max, hlen), hbel_addr, hstk))
      +htop: {Iv.SlotVal(rs2, xb2, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk))) == St.Val64(v) : Word(64n)} =
        (%Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)), d, ed) : {Iv.SlotVal(rs2, xb2, rbp, ctx, _) == St.Val64(v) : Word(64n)};
         %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(d)), St.Bytes.load64(xb2, addr)) == St.Val64(v) : Word(64n)};
         Equal.trans(Word(64n), St.Bytes.load64(xb2, addr), XE.Regs.get(rs, src), St.Val64(v),
           St.load64.store64.eq(xbytes, addr, XE.Regs.get(rs, src)), ev))
      (Mc.StoreRbp.steps(slot), (rs2, (xb2,
        (store_rbp.steps.le2.go(U32.is_lt(slot, 268435456)),
         (st2, (erip_f, (hp2, (hbel_m1, (htop, hstk_rest)))))))))

def step.store_slot(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +src: U32, +rsp: Word(64n), +rbp: Word(64n),
  +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value,
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)) == d : U32},
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  +ev: {XE.Regs.get(rs, src) == St.Val64(v) : Word(64n)},
  +hfs: FrameStack(rbp, rsp, ctx), +hok: SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
         Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}))))))>>>:
  step.store_slot.if(U32.is_lt(d, 8), e, rs, xbytes, bits, ctx, d, src, rsp, rbp, stk, v, {==}, hs, ed, hlen, ev, hfs, hok, hp, hstk, cs, hc)

# 4.2 Result types (OpOk, OpTrap, OpRet) and ALU 1-step wrappers

def OpOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +stk2: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 24n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits2)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
         Iv.StackRel(rs2, xb2, rbp, ctx, stk2)))))))>>>>

def OpTrap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.State, s_mid =>
    K.P2({Nat.is_le(k, 10n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), s_mid),
         {XE.Exec.step(s_mid) == XE.Step.trap{} : XE.Step}))>>

def OpRet(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +rbp: Word(64n), +v: Sx.Wasm.Value) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 3n) == True{} : Bool},
    K.P2({Nat.is_le(k, 5n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n)), rs2, xbytes, bits)),
    K.P2({XE.Regs.get(rs2, 0) == St.Val64(v) : Word(64n)},
    K.P2({XE.Regs.rip(rs2) == St.Bytes.load64(xbytes, Word.add(64n, rbp, XW.U64.from_nat(8n))) : Word(64n)},
         Iv.PinnedRegs(rs2, Word.add(64n, Word.add(64n, rbp, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, rbp)))))))>>

# Step-count arithmetic helpers
def nat.ge0(x: Nat) -> {Nat.is_ge(x, 0n) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def nat.ge1.add_l(a: Nat, b: Nat, h: {Nat.is_ge(a, 1n) == True{} : Bool}) -> {Nat.is_ge(Nat.add(a, b), 1n) == True{} : Bool}:
  match a:
    case 0n: K.ff({Nat.is_ge(b, 1n) == True{} : Bool}, h)
    case 1n+p: nat.ge0(Nat.add(p, b))

def nat.ge1.add_r(a: Nat, b: Nat, h: {Nat.is_ge(b, 1n) == True{} : Bool}) -> {Nat.is_ge(Nat.add(a, b), 1n) == True{} : Bool}:
  match a:
    case 0n: h
    case 1n+p: nat.ge0(Nat.add(p, b))

def nat.le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, hab: {Nat.is_le(a, b) == True{} : Bool}, hcd: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  K.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d),
    (%Equal.sym(Nat, Nat.add(a, c), Nat.add(c, a), K.add.comm(a, c)) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), K.add.comm(b, c)) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool};
     K.le.mono(c, a, b, hab)),
    K.le.mono(b, c, d, hcd))

# ALU 1-step wrappers (convert Mc.step.rr64.alu / Mc.step.rr32.alu to XSt.Steps(1n, ...))
def step.alu64.w(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32, +val: Word(64n), +fl: XW.Flags,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  hev: {XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)) == XE.AluRes{val, fl, True{}} : XE.AluRes},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr64(op, dst, src, o), Xe.pure.rr64(op, dst, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), fl), dst, val), xbytes, bits)):
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, val)
  +es = Mc.step.rr64.alu(e, rs, xbytes, bits, op, aop, dst, src, hop, hd, hs, cs, hc)
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(XE.AluRes, XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)), XE.AluRes{val, fl, True{}}, hev) :
         {XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)), Mc.StateOf(e, rs2, xbytes, bits),
         Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits)))))

def step.alu64.f(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32, +val: Word(64n), +fl: XW.Flags,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  hev: {XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)) == XE.AluRes{val, fl, False{}} : XE.AluRes},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr64(op, dst, src, o), Xe.pure.rr64(op, dst, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), fl), xbytes, bits)):
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set_flags(rs1, fl)
  +es = Mc.step.rr64.alu(e, rs, xbytes, bits, op, aop, dst, src, hop, hd, hs, cs, hc)
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(XE.AluRes, XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)), XE.AluRes{val, fl, False{}}, hev) :
         {XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2), Mc.StateOf(e, rs2, xbytes, bits),
         Mc.state.with_r(e, rs, rs2, xbytes, bits)))))

def step.alu32.w(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32, +val: Word(64n), +fl: XW.Flags,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  hev: {XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)) == XE.AluRes{val, fl, True{}} : XE.AluRes},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)))), fl), dst, XW.U64.zext32(val)), xbytes, bits)):
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XW.U64.zext32(val))
  +es = Mc.step.rr32.alu(e, rs, xbytes, bits, op, aop, dst, src, hop, hnr, hd, hs, cs, hc)
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(XE.AluRes, XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)), XE.AluRes{val, fl, True{}}, hev) :
         {XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)), Mc.StateOf(e, rs2, xbytes, bits),
         Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits)))))

def step.alu32.f(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32, +val: Word(64n), +fl: XW.Flags,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  hev: {XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)) == XE.AluRes{val, fl, False{}} : XE.AluRes},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)))), fl), xbytes, bits)):
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set_flags(rs1, fl)
  +es = Mc.step.rr32.alu(e, rs, xbytes, bits, op, aop, dst, src, hop, hnr, hd, hs, cs, hc)
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(XE.AluRes, XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src)), XE.AluRes{val, fl, False{}}, hev) :
         {XE.Alu.apply(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2), Mc.StateOf(e, rs2, xbytes, bits),
         Mc.state.with_r(e, rs, rs2, xbytes, bits)))))

# 4.3 Shared combinators for binary/unary opcodes (Section 4B)

def list.app.nil(-A: Data, xs: List<&2, A>) -> {K.app(A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}: Equal.cong(List<&2, A>, List<&2, A>, z => Con{h, z}, K.app(A, t, Nil{}), t, list.app.nil(A, t))

def pure.bs.uniq(f: Ob.Out -> Ob.Out, pf1: Xe.Pure(f), pf2: Xe.Pure(f)) ->
  {Xe.pure.bs(f, pf1) == Xe.pure.bs(f, pf2) : Bs()}:
  (+bs1, hf1) = pf1
  (+bs2, hf2) = pf2
  +o2 = f(Xe.Out.empty())
  +e1 = Xe.step.bytes(Xe.Out.empty(), o2, bs1, Xe.No.rows(), Nil{}, hf1(Xe.Out.empty(), Unit{}))
  +e2 = Xe.step.bytes(Xe.Out.empty(), o2, bs2, Xe.No.rows(), Nil{}, hf2(Xe.Out.empty(), Unit{}))
  Equal.trans(Bs(), bs1, K.app(Word(8n), bs1, Nil{}), bs2,
    Equal.sym(Bs(), K.app(Word(8n), bs1, Nil{}), bs1, list.app.nil(Word(8n), bs1)),
    Equal.trans(Bs(), K.app(Word(8n), bs1, Nil{}), Xe.Out.bytes(o2, Xe.No.rows(), Nil{}), bs2,
      Equal.sym(Bs(), Xe.Out.bytes(o2, Xe.No.rows(), Nil{}), K.app(Word(8n), bs1, Nil{}), e1),
      Equal.trans(Bs(), Xe.Out.bytes(o2, Xe.No.rows(), Nil{}), K.app(Word(8n), bs2, Nil{}), bs2,
        e2, list.app.nil(Word(8n), bs2))))

# Data-valued slot-register preservation (j in 0..7, excluding dst; dst=3 means all 8 preserved)
def SlotEqAt(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +j: U32) -> Data:
  Bool.pick(Data, U32.is_eq(Ob.Slot.reg(j), dst), Unit, {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)})

def SlotRegsEx(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32) -> Data:
  K.P2(SlotEqAt(rs0, rs1, dst, 0),
  K.P2(SlotEqAt(rs0, rs1, dst, 1),
  K.P2(SlotEqAt(rs0, rs1, dst, 2),
  K.P2(SlotEqAt(rs0, rs1, dst, 3),
  K.P2(SlotEqAt(rs0, rs1, dst, 4),
  K.P2(SlotEqAt(rs0, rs1, dst, 5),
  K.P2(SlotEqAt(rs0, rs1, dst, 6),
       SlotEqAt(rs0, rs1, dst, 7))))))))

def slot_eq_at.get(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +j: U32,
  hne: {U32.is_eq(Ob.Slot.reg(j), dst) == False{} : Bool}, h: SlotEqAt(rs0, rs1, dst, j)) ->
  {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)}:
  %hne : Bool.pick(Data, _, Unit, {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)})
  h

def slot_regs_ex.at.go(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, h: SlotRegsEx(rs0, rs1, dst), b0: Bool, b1: Bool, b2: Bool) ->
  SlotEqAt(rs0, rs1, dst, Dc.Reg4(b0, b1, b2, False{})):
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, h7))))))) = h
  match b0 b1 b2:
    case False{} False{} False{}: h0
    case True{}  False{} False{}: h1
    case False{} True{}  False{}: h2
    case True{}  True{}  False{}: h3
    case False{} False{} True{}:  h4
    case True{}  False{} True{}:  h5
    case False{} True{}  True{}:  h6
    case True{}  True{}  True{}:  h7

def slot_regs_ex.at(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +j: U32, hj: {U32.is_lt(j, 8) == True{} : Bool}, h: SlotRegsEx(rs0, rs1, dst)) ->
  SlotEqAt(rs0, rs1, dst, j):
  St.slot8.elim(u => SlotEqAt(rs0, rs1, dst, u), j, hj, b0 => b1 => b2 => slot_regs_ex.at.go(rs0, rs1, dst, h, b0, b1, b2))

def slot_regs_ex.get(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +j: U32,
  hj: {U32.is_lt(j, 8) == True{} : Bool}, hne: {U32.is_eq(Ob.Slot.reg(j), dst) == False{} : Bool}, h: SlotRegsEx(rs0, rs1, dst)) ->
  {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)}:
  slot_eq_at.get(rs0, rs1, dst, j, hne, slot_regs_ex.at(rs0, rs1, dst, j, hj, h))

def slot_val.of_regs.if(lt8: Bool, +rs0: XE.Regs, +rs1: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32,
  +hlt: {U32.is_lt(d, 8) == lt8 : Bool}, +heq: SlotRegsEx(rs0, rs1, 3)) ->
  {Iv.SlotVal(rs1, xbytes, rbp, ctx, d) == Iv.SlotVal(rs0, xbytes, rbp, ctx, d) : Word(64n)}:
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      slot_regs_ex.get(rs0, rs1, 3, d, hlt, St.slot_reg.ne_reserved(d, 3, hlt, {==}), heq)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}

def stack_rel.of_regs(+rs0: XE.Regs, +rs1: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>,
  +heq: SlotRegsEx(rs0, rs1, 3), hs: Iv.StackRel(rs0, xbytes, rbp, ctx, stk)) -> Iv.StackRel(rs1, xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+val, +rest}:
      (h0, hr) = hs
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs1, xbytes, rbp, ctx, d), Iv.SlotVal(rs0, xbytes, rbp, ctx, d), St.Val64(val),
         slot_val.of_regs.if(U32.is_lt(d, 8), rs0, rs1, xbytes, rbp, ctx, d, {==}, heq), h0),
       stack_rel.of_regs(rs0, rs1, xbytes, rbp, ctx, rest, heq, hr))

def u32.eq.refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, a), Word.cmp(32n, H.bits(a), H.bits(a)), u32.cmp.bits(a, a)) : {Cmp.is_eq(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, H.bits(a), H.bits(a)), EQ{}, W.cmp.same(32n, H.bits(a))) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def u32.ne.sym.go(eq2: Bool, +a: U32, +b: U32, eb: {U32.is_eq(b, a) == eq2 : Bool}, h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  match eq2:
    case False{}: eb
    case True{}:
      +eab: {b == a : U32} = Q.eq.of(b, a, eb)
      K.ft({U32.is_eq(b, a) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
        (%Equal.sym(U32, b, a, eab) : {True{} == U32.is_eq(a, _) : Bool}; Equal.sym(Bool, U32.is_eq(a, a), True{}, u32.eq.refl(a))), h))

def u32.ne.sym(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  u32.ne.sym.go(U32.is_eq(b, a), a, b, {==}, h)

def u32.lt.ne.go(eq: Bool, +a: U32, +b: U32, e: {U32.is_eq(a, b) == eq : Bool}, hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  match eq:
    case False{}: e
    case True{}:
      +eab: {a == b : U32} = Q.eq.of(a, b, e)
      +hself: {U32.is_lt(b, b) == True{} : Bool} = (%eab : {U32.is_lt(_, b) == True{} : Bool}; hlt)
      +hfalse: {U32.is_lt(b, b) == False{} : Bool} =
        (%Equal.sym(Cmp, U32.cmp(b, b), Word.cmp(32n, H.bits(b), H.bits(b)), u32.cmp.bits(b, b)) : {Cmp.is_lt(_) == False{} : Bool};
         %Equal.sym(Cmp, Word.cmp(32n, H.bits(b), H.bits(b)), EQ{}, W.cmp.same(32n, H.bits(b))) : {Cmp.is_lt(_) == False{} : Bool}; {==})
      K.ft({U32.is_eq(a, b) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(b, b), False{}, Equal.sym(Bool, U32.is_lt(b, b), True{}, hself), hfalse))

def u32.lt.ne(+a: U32, +b: U32, hlt: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  u32.lt.ne.go(U32.is_eq(a, b), a, b, {==}, hlt)

def nat.lt.succ(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat.lt.succ(p)

def nat.le.cmp_le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: K.ff({False{} == True{} : Bool}, h)
    case 1n+p 1n+q: nat.le.cmp_le(p, q, h)

def u32.sub.to_nat(+a: U32, +b: U32, hle: {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +hle_n: {Nat.is_le(N.to(32n, H.bits(b)), N.to(32n, H.bits(a))) == True{} : Bool} =
    (%u32.to_nat.bits(b) : {Nat.is_le(_, N.to(32n, H.bits(a))) == True{} : Bool};
     %u32.to_nat.bits(a) : {Nat.is_le(U32.to_nat(b), _) == True{} : Bool}; hle)
  +hcmp: {Cmp.is_le(Word.cmp(32n, H.bits(b), H.bits(a))) == True{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(32n, H.bits(b), H.bits(a)), Nat.cmp(N.to(32n, H.bits(b)), N.to(32n, H.bits(a))), Q.cmp.to(32n, H.bits(b), H.bits(a))) :
       {Cmp.is_le(_) == True{} : Bool};
     nat.le.cmp_le(N.to(32n, H.bits(b)), N.to(32n, H.bits(a)), hle_n))
  +hsub_w: {N.to(32n, H.bits(U32.sub(a, b))) == Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))) : Nat} =
    Equal.trans(Nat, N.to(32n, H.bits(U32.sub(a, b))), N.to(32n, Word.sub(32n, H.bits(a), H.bits(b))),
      Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))),
      Equal.cong(Word(32n), Nat, z => N.to(32n, z), H.bits(U32.sub(a, b)), Word.sub(32n, H.bits(a), H.bits(b)), Iv.u32.sub.bits(a, b)),
      word.to_sub(32n, H.bits(a), H.bits(b), hcmp))
  Equal.trans(Nat, U32.to_nat(U32.sub(a, b)), N.to(32n, H.bits(U32.sub(a, b))), Nat.sub(U32.to_nat(a), U32.to_nat(b)),
    u32.to_nat.bits(U32.sub(a, b)),
    Equal.trans(Nat, N.to(32n, H.bits(U32.sub(a, b))), Nat.sub(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))),
      Nat.sub(U32.to_nat(a), U32.to_nat(b)), hsub_w,
      (%u32.to_nat.bits(a) : {Nat.sub(_, N.to(32n, H.bits(b))) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat};
       %u32.to_nat.bits(b) : {Nat.sub(U32.to_nat(a), _) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat};
       {==})))

def u32.sub1.nat(+d: U32, +n: Nat, +hd: {U32.to_nat(d) == 1n+n : Nat}) ->
  K.P2({U32.to_nat(U32.sub(d, 1)) == n : Nat},
  K.P2({U32.from_nat(n) == U32.sub(d, 1) : U32},
       {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool})):
  +hle1: {Nat.is_le(1n, U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), 1n+n, hd) : {Nat.is_le(1n, _) == True{} : Bool}; nat.le0(n))
  +en: {U32.to_nat(U32.sub(d, 1)) == n : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.sub(d, 1)), Nat.sub(U32.to_nat(d), 1n), n,
      u32.sub.to_nat(d, 1, hle1),
      (%Equal.sym(Nat, U32.to_nat(d), 1n+n, hd) : {Nat.sub(_, 1n) == n : Nat}; nat.sub.zero(n)))
  +ef: {U32.from_nat(n) == U32.sub(d, 1) : U32} =
    Equal.trans(U32, U32.from_nat(n), U32.from_nat(U32.to_nat(U32.sub(d, 1))), U32.sub(d, 1),
      Equal.cong(Nat, U32, z => U32.from_nat(z), n, U32.to_nat(U32.sub(d, 1)), Equal.sym(Nat, U32.to_nat(U32.sub(d, 1)), n, en)),
      u32.from_to_nat(U32.sub(d, 1)))
  +hlt_n: {Nat.is_lt(n, U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), 1n+n, hd) : {Nat.is_lt(n, _) == True{} : Bool}; nat.lt.succ(n))
  +hlt: {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool} =
    (%ef : {U32.is_lt(_, d) == True{} : Bool}; u32.from_nat.lt_u32(n, d, hlt_n))
  (en, (ef, hlt))

def u32.sub2.nat(+d: U32, +n: Nat, +hd: {U32.to_nat(d) == 2n+n : Nat}) ->
  K.P2({U32.to_nat(U32.sub(d, 2)) == n : Nat},
  K.P2({U32.from_nat(n) == U32.sub(d, 2) : U32},
       {U32.is_lt(U32.sub(d, 2), U32.sub(d, 1)) == True{} : Bool})):
  +hle2: {Nat.is_le(2n, U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), 2n+n, hd) : {Nat.is_le(2n, _) == True{} : Bool}; nat.le0(n))
  +en: {U32.to_nat(U32.sub(d, 2)) == n : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.sub(d, 2)), Nat.sub(U32.to_nat(d), 2n), n,
      u32.sub.to_nat(d, 2, hle2),
      (%Equal.sym(Nat, U32.to_nat(d), 2n+n, hd) : {Nat.sub(_, 2n) == n : Nat}; nat.sub.zero(n)))
  +ef: {U32.from_nat(n) == U32.sub(d, 2) : U32} =
    Equal.trans(U32, U32.from_nat(n), U32.from_nat(U32.to_nat(U32.sub(d, 2))), U32.sub(d, 2),
      Equal.cong(Nat, U32, z => U32.from_nat(z), n, U32.to_nat(U32.sub(d, 2)), Equal.sym(Nat, U32.to_nat(U32.sub(d, 2)), n, en)),
      u32.from_to_nat(U32.sub(d, 2)))
  +s1 = u32.sub1.nat(d, 1n+n, hd)
  +eb = p2.fst({U32.to_nat(U32.sub(d, 1)) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == U32.sub(d, 1) : U32}, {U32.is_lt(U32.sub(d, 1), d) == True{} : Bool}), s1)
  +hlt_n: {Nat.is_lt(n, U32.to_nat(U32.sub(d, 1))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(d, 1)), 1n+n, eb) : {Nat.is_lt(n, _) == True{} : Bool}; nat.lt.succ(n))
  +hlt: {U32.is_lt(U32.sub(d, 2), U32.sub(d, 1)) == True{} : Bool} =
    (%ef : {U32.is_lt(_, U32.sub(d, 1)) == True{} : Bool}; u32.from_nat.lt_u32(n, U32.sub(d, 1), hlt_n))
  (en, (ef, hlt))

def u32.sub3.nat(+d: U32, +n: Nat, +hd: {U32.to_nat(d) == 3n+n : Nat}) ->
  K.P2({U32.to_nat(U32.sub(d, 3)) == n : Nat},
  K.P2({U32.from_nat(n) == U32.sub(d, 3) : U32},
       {U32.is_lt(U32.sub(d, 3), U32.sub(d, 2)) == True{} : Bool})):
  +hle3: {Nat.is_le(3n, U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), 3n+n, hd) : {Nat.is_le(3n, _) == True{} : Bool}; nat.le0(n))
  +en: {U32.to_nat(U32.sub(d, 3)) == n : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.sub(d, 3)), Nat.sub(U32.to_nat(d), 3n), n,
      u32.sub.to_nat(d, 3, hle3),
      (%Equal.sym(Nat, U32.to_nat(d), 3n+n, hd) : {Nat.sub(_, 3n) == n : Nat}; nat.sub.zero(n)))
  +ef: {U32.from_nat(n) == U32.sub(d, 3) : U32} =
    Equal.trans(U32, U32.from_nat(n), U32.from_nat(U32.to_nat(U32.sub(d, 3))), U32.sub(d, 3),
      Equal.cong(Nat, U32, z => U32.from_nat(z), n, U32.to_nat(U32.sub(d, 3)), Equal.sym(Nat, U32.to_nat(U32.sub(d, 3)), n, en)),
      u32.from_to_nat(U32.sub(d, 3)))
  +s2 = u32.sub2.nat(d, 1n+n, hd)
  +ea = p2.fst({U32.to_nat(U32.sub(d, 2)) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == U32.sub(d, 2) : U32}, {U32.is_lt(U32.sub(d, 2), U32.sub(d, 1)) == True{} : Bool}), s2)
  +hlt_n: {Nat.is_lt(n, U32.to_nat(U32.sub(d, 2))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(d, 2)), 1n+n, ea) : {Nat.is_lt(n, _) == True{} : Bool}; nat.lt.succ(n))
  +hlt: {U32.is_lt(U32.sub(d, 3), U32.sub(d, 2)) == True{} : Bool} =
    (%ef : {U32.is_lt(_, U32.sub(d, 2)) == True{} : Bool}; u32.from_nat.lt_u32(n, U32.sub(d, 2), hlt_n))
  (en, (ef, hlt))

# Generic 3-way binary op pattern (shared by bin64, bin32, mul64, mul32, cmp)
def BinStep(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +vres: Word(64n)) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2({XE.Regs.get(rs2, dst) == vres : Word(64n)},
         SlotRegsEx(rs, rs2, dst)))))))>>>

def pure.then4(f: Ob.Out -> Ob.Out, g: Ob.Out -> Ob.Out, h: Ob.Out -> Ob.Out, k: Ob.Out -> Ob.Out,
  pf: Xe.Pure(f), pg: Xe.Pure(g), ph: Xe.Pure(h), pk: Xe.Pure(k)) -> Xe.Pure(o => k(h(g(f(o))))):
  (+bs1, hf) = pf
  (+bs2, hg) = pg
  (+bs3, hh) = ph
  (+bs4, hk) = pk
  (K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), +o => +ok =>
    +o1 = f(o)
    +o2 = g(o1)
    +o3 = h(o2)
    +o4 = k(o3)
    +s1 = hf(o, ok)
    +s2 = hg(o1, Xe.step.wait_ok(o, o1, bs1, s1))
    +s3 = hh(o2, Xe.step.wait_ok(o1, o2, bs2, s2))
    +s4 = hk(o3, Xe.step.wait_ok(o2, o3, bs3, s3))
    Xe.step.then(o, o1, o4, bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4)), s1,
      Xe.step.then(o1, o2, o4, bs2, K.app(Word(8n), bs3, bs4), s2,
        Xe.step.then(o2, o3, o4, bs3, bs4, s3, s4))))

def pure.bs.then4(-f: Ob.Out -> Ob.Out, -g: Ob.Out -> Ob.Out, -h: Ob.Out -> Ob.Out, -k: Ob.Out -> Ob.Out,
  pf: Xe.Pure(f), pg: Xe.Pure(g), ph: Xe.Pure(h), pk: Xe.Pure(k)) ->
  {Xe.pure.bs(o => k(h(g(f(o)))), pure.then4(f, g, h, k, pf, pg, ph, pk)) ==
   K.app(Word(8n), Xe.pure.bs(f, pf), K.app(Word(8n), Xe.pure.bs(g, pg), K.app(Word(8n), Xe.pure.bs(h, ph), Xe.pure.bs(k, pk)))) : Bs()}:
  (+bs1, _) = pf
  (+bs2, _) = pg
  (+bs3, _) = ph
  (+bs4, _) = pk
  {==}

def Bin2.out(f0: Ob.Out -> Ob.Out, f1: Ob.Out -> Ob.Out, f2: Ob.Out -> Ob.Out, +ctx: Ob.Ctx, +d: U32, o: Ob.Out) -> Ob.Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  Ob.If.out(U32.is_lt(b, 8), f0,
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => f1(Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), f2(Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1), o)

def pure.bin2(f0: Ob.Out -> Ob.Out, f1: Ob.Out -> Ob.Out, f2: Ob.Out -> Ob.Out,
  pf0: Xe.Pure(f0), pf1: Xe.Pure(f1), pf2: Xe.Pure(f2), +ctx: Ob.Ctx, +d: U32) ->
  Xe.Pure(o => Bin2.out(f0, f1, f2, ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  Xe.pure.if(U32.is_lt(b, 8), f0,
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => f1(Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), f2(Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1),
    pf0,
    Xe.pure.if(U32.is_lt(a, 8),
      o2 => f1(Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), f2(Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))),
      Xe.pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), f1, Xe.pure.load_slot(ctx, b, Ob.R.r11()), pf1),
      pure.then4(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o), f2, o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
        Xe.pure.load_slot(ctx, b, Ob.R.r11()), Xe.pure.load_slot(ctx, a, Ob.R.rbx()), pf2, Xe.pure.store_slot(ctx, a, Ob.R.rbx()))))

def stack_rel.of_bin(+rs0: XE.Regs, +rs1: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  stk: List<&2, Sx.Wasm.Value>, +a: U32,
  +ha: {U32.is_lt(a, 8) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(a)) == True{} : Bool},
  +hother: SlotRegsEx(rs0, rs1, Ob.Slot.reg(a)),
  hs: Iv.StackRel(rs0, xbytes, rbp, ctx, stk)) -> Iv.StackRel(rs1, xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+val, +rest}:
      (h0, hr) = hs
      +j = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      +hj_lt_a: {U32.is_lt(j, a) == True{} : Bool} =
        u32.from_nat.lt_u32(List.length(&2, Sx.Wasm.Value, rest), a, nat.le_succ.lt(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), hlen))
      +hj8: {U32.is_lt(j, 8) == True{} : Bool} = u32.lt_trans(j, a, 8, hj_lt_a, ha)
      +hne_ja: {U32.is_eq(j, a) == False{} : Bool} = u32.lt.ne(j, a, hj_lt_a)
      +hne_reg: {U32.is_eq(Ob.Slot.reg(j), Ob.Slot.reg(a)) == False{} : Bool} = St.slot_reg.inj(j, a, hj8, ha, hne_ja)
      +e0: {Iv.SlotVal(rs1, xbytes, rbp, ctx, j) == St.Val64(val) : Word(64n)} =
        (%Equal.sym(Bool, U32.is_lt(j, 8), True{}, hj8) :
           {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) == St.Val64(val) : Word(64n)};
         Equal.trans(Word(64n), XE.Regs.get(rs1, Ob.Slot.reg(j)), XE.Regs.get(rs0, Ob.Slot.reg(j)), St.Val64(val),
           slot_regs_ex.get(rs0, rs1, Ob.Slot.reg(a), j, hj8, hne_reg, hother),
           (%hj8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) == St.Val64(val) : Word(64n)}; h0)))
      (e0, stack_rel.of_bin(rs0, rs1, xbytes, rbp, ctx, rest, a, ha,
        K.lt.weak(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), nat.le_succ.lt(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), hlen)),
        hother, hr))

def pure.if.bs(c: Bool, -a: Ob.Out -> Ob.Out, -b: Ob.Out -> Ob.Out, pa: Xe.Pure(a), pb: Xe.Pure(b)) ->
  {Xe.pure.bs(o => Ob.If.out(c, a, b, o), Xe.pure.if(c, a, b, pa, pb)) == Bool.pick(Bs(), c, Xe.pure.bs(a, pa), Xe.pure.bs(b, pb)) : Bs()}:
  match c:
    case True{}: {==}
    case False{}: {==}

def use_load(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -ctx: Ob.Ctx, -d: U32, -dst: U32, -R: Data,
  res: Sigma<&2, &2, Nat, k =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
        Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
          dst, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, d)), xbytes, bits)))>,
  f: @+k: Nat -> ({Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
        dst, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, d)), xbytes, bits)) -> R)) -> R:
  (+k, (hk, hst)) = res
  f(k, hk, hst)

def use_store(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -ctx: Ob.Ctx, -d: U32, -src: U32, -rsp: Word(64n), -rbp: Word(64n), -stk: List<&2, Sx.Wasm.Value>, -v: Sx.Wasm.Value, -R: Data,
  res: Sigma<&2, &2, Nat, k =>
    Sigma<&2, &2, XE.Regs, rs2 =>
    Sigma<&2, &2, XM.Bytes, xb2 =>
      K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
      K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)},
      K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
      K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
           Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}))))))>>>,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+xb2: XM.Bytes -> ({Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) ->
    Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}) -> R)) -> R:
  (+k, (+rs2, (+xb2, (hk, (hst, (herip, (hp2, (hbel, hstk2)))))))) = res
  f(k, rs2, xb2, hk, hst, herip, hp2, hbel, hstk2)

def use_bin(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -rsp: Word(64n), -rbp: Word(64n), -dst: U32, -bs: Bs(), -vres: Word(64n), -R: Data,
  res: BinStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres),
  f: @+k: Nat -> @+rs2: XE.Regs -> @+bits2: List<&2, Bool> -> (
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 3n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> {XE.Regs.get(rs2, dst) == vres : Word(64n)} ->
    SlotRegsEx(rs, rs2, dst) -> R)) -> R:
  (+k, (+rs2, (+bits2, (hge1, (hle3, (hst, (herip, (hp2, (hres, hother))))))))) = res
  f(k, rs2, bits2, hge1, hle3, hst, herip, hp2, hres, hother)

def pinned.rbp(-rs: XE.Regs, -rsp: Word(64n), -rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 5) == rbp : Word(64n)}:
  (_, (erbp, _)) = hp
  erbp

# Split pure.bin2 bytes on blt / alt cleanly
def pure.if.t(c: Bool, -a: Ob.Out -> Ob.Out, -b: Ob.Out -> Ob.Out, -pa: Xe.Pure(a), -pb: Xe.Pure(b), hc: {c == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.If.out(c, a, b, o), Xe.pure.if(c, a, b, pa, pb)) == Xe.pure.bs(a, pa) : Bs()}:
  match c:
    case True{}: {==}
    case False{}: K.ft({Xe.pure.bs(o => Ob.If.out(False{}, a, b, o), Xe.pure.if(False{}, a, b, pa, pb)) == Xe.pure.bs(a, pa) : Bs()}, Equal.sym(Bool, False{}, True{}, hc))

def pure.if.f(c: Bool, -a: Ob.Out -> Ob.Out, -b: Ob.Out -> Ob.Out, -pa: Xe.Pure(a), -pb: Xe.Pure(b), hc: {c == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.If.out(c, a, b, o), Xe.pure.if(c, a, b, pa, pb)) == Xe.pure.bs(b, pb) : Bs()}:
  match c:
    case True{}: K.ft({Xe.pure.bs(o => Ob.If.out(True{}, a, b, o), Xe.pure.if(True{}, a, b, pa, pb)) == Xe.pure.bs(b, pb) : Bs()}, hc)
    case False{}: {==}

def pure.bin2.t(+ctx: Ob.Ctx, +d: U32, -f0: Ob.Out -> Ob.Out, -f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out,
  -pf0: Xe.Pure(f0), -pf1: Xe.Pure(f1), -pf2: Xe.Pure(f2), hblt: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Bin2.out(f0, f1, f2, ctx, d, o), pure.bin2(f0, f1, f2, pf0, pf1, pf2, ctx, d)) == Xe.pure.bs(f0, pf0) : Bs()}:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if.t(U32.is_lt(b, 8), f0,
    o1 => Ob.If.out(U32.is_lt(a, 8), o2 => f1(Ob.Load.slot(ctx, b, 11, o2)), o2 => Ob.Store.slot(ctx, a, 3, f2(Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o2)))), o1),
    pf0,
    Xe.pure.if(U32.is_lt(a, 8), o2 => f1(Ob.Load.slot(ctx, b, 11, o2)),
      o2 => Ob.Store.slot(ctx, a, 3, f2(Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o2)))),
      Xe.pure.then(o => Ob.Load.slot(ctx, b, 11, o), f1, Xe.pure.load_slot(ctx, b, 11), pf1),
      pure.then4(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o), f2, o => Ob.Store.slot(ctx, a, 3, o),
        Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3), pf2, Xe.pure.store_slot(ctx, a, 3))),
    hblt)

def pure.bin2.ft(+ctx: Ob.Ctx, +d: U32, -f0: Ob.Out -> Ob.Out, -f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out,
  -pf0: Xe.Pure(f0), pf1: Xe.Pure(f1), -pf2: Xe.Pure(f2),
  hblt: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}, halt: {U32.is_lt(U32.sub(d, 2), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Bin2.out(f0, f1, f2, ctx, d, o), pure.bin2(f0, f1, f2, pf0, pf1, pf2, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)), Xe.pure.bs(f1, pf1)) : Bs()}:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  -f_br: Ob.Out -> Ob.Out = o2 => f1(Ob.Load.slot(ctx, b, 11, o2))
  -f_sp: Ob.Out -> Ob.Out = o2 => Ob.Store.slot(ctx, a, 3, f2(Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o2))))
  -p_br = Xe.pure.then(o => Ob.Load.slot(ctx, b, 11, o), f1, Xe.pure.load_slot(ctx, b, 11), pf1)
  -p_sp = pure.then4(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o), f2, o => Ob.Store.slot(ctx, a, 3, o),
    Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3), pf2, Xe.pure.store_slot(ctx, a, 3))
  -p_else = Xe.pure.if(U32.is_lt(a, 8), f_br, f_sp, p_br, p_sp)
  Equal.trans(Bs(),
    Xe.pure.bs(o => Bin2.out(f0, f1, f2, ctx, d, o), pure.bin2(f0, f1, f2, pf0, pf1, pf2, ctx, d)),
    Xe.pure.bs(o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), p_else),
    K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11)), Xe.pure.bs(f1, pf1)),
    pure.if.f(U32.is_lt(b, 8), f0, o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), pf0, p_else, hblt),
    Equal.trans(Bs(),
      Xe.pure.bs(o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), p_else),
      Xe.pure.bs(f_br, p_br),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11)), Xe.pure.bs(f1, pf1)),
      pure.if.t(U32.is_lt(a, 8), f_br, f_sp, p_br, p_sp, halt),
      Xe.pure.bs.then(o => Ob.Load.slot(ctx, b, 11, o), f1, Xe.pure.load_slot(ctx, b, 11), pf1)))

def pure.bin2.ff(+ctx: Ob.Ctx, +d: U32, -f0: Ob.Out -> Ob.Out, -f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out,
  -pf0: Xe.Pure(f0), -pf1: Xe.Pure(f1), pf2: Xe.Pure(f2),
  hblt: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}, halt: {U32.is_lt(U32.sub(d, 2), 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Bin2.out(f0, f1, f2, ctx, d, o), pure.bin2(f0, f1, f2, pf0, pf1, pf2, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 3)),
   K.app(Word(8n), Xe.pure.bs(f2, pf2),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 2), 3, o), Xe.pure.store_slot(ctx, U32.sub(d, 2), 3))))) : Bs()}:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  -f_br: Ob.Out -> Ob.Out = o2 => f1(Ob.Load.slot(ctx, b, 11, o2))
  -f_sp: Ob.Out -> Ob.Out = o2 => Ob.Store.slot(ctx, a, 3, f2(Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o2))))
  -p_br = Xe.pure.then(o => Ob.Load.slot(ctx, b, 11, o), f1, Xe.pure.load_slot(ctx, b, 11), pf1)
  -p_sp = pure.then4(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o), f2, o => Ob.Store.slot(ctx, a, 3, o),
    Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3), pf2, Xe.pure.store_slot(ctx, a, 3))
  -p_else = Xe.pure.if(U32.is_lt(a, 8), f_br, f_sp, p_br, p_sp)
  +bs_lb = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11))
  +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
  +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Bin2.out(f0, f1, f2, ctx, d, o), pure.bin2(f0, f1, f2, pf0, pf1, pf2, ctx, d)),
    Xe.pure.bs(o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), p_else),
    K.app(Word(8n), bs_lb, K.app(Word(8n), bs_la, K.app(Word(8n), Xe.pure.bs(f2, pf2), bs_st))),
    pure.if.f(U32.is_lt(b, 8), f0, o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), pf0, p_else, hblt),
    Equal.trans(Bs(),
      Xe.pure.bs(o1 => Ob.If.out(U32.is_lt(a, 8), f_br, f_sp, o1), p_else),
      Xe.pure.bs(f_sp, p_sp),
      K.app(Word(8n), bs_lb, K.app(Word(8n), bs_la, K.app(Word(8n), Xe.pure.bs(f2, pf2), bs_st))),
      pure.if.f(U32.is_lt(a, 8), f_br, f_sp, p_br, p_sp, halt),
      pure.bs.then4(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o), f2, o => Ob.Store.slot(ctx, a, 3, o),
        Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3), pf2, Xe.pure.store_slot(ctx, a, 3))))

def step.bin2.go(blt: Bool, alt: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +va: Sx.Wasm.Value, +vb: Sx.Wasm.Value, +vres: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  -f: U32 -> U32 -> Ob.Out -> Ob.Out,
  bs_of: U32 -> U32 -> Bs(),
  pf0: Xe.Pure(o => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o)),
  pf1: Xe.Pure(o => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o)),
  pf2: Xe.Pure(o => f(3, 11, o)),
  +e0: {Xe.pure.bs(o => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o), pf0) == bs_of(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1))) : Bs()},
  +e1: {Xe.pure.bs(o => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o), pf1) == bs_of(Ob.Slot.reg(U32.sub(d, 2)), 11) : Bs()},
  +e2: {Xe.pure.bs(o => f(3, 11, o), pf2) == bs_of(3, 11) : Bs()},
  +bs_all: Bs(),
  +ebs_in: {bs_all == Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o1),
             o1 => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
             pure.bin2(o1 => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o1),
               o1 => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)) : Bs()},
  +hblt: {U32.is_lt(U32.sub(d, 1), 8) == blt : Bool},
  +halt: {U32.is_lt(U32.sub(d, 2), 8) == alt : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{vb, Con{va, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  hcore: @+rs0: XE.Regs -> @+bits0: List<&2, Bool> -> @+dst: U32 -> @+src: U32 ->
    ({U32.is_lt(dst, 16) == True{} : Bool} -> {U32.is_lt(src, 16) == True{} : Bool} ->
     {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
     {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
     {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
     {U32.is_eq(dst, 11) == False{} : Bool} ->
     {XE.Regs.get(rs0, dst) == St.Val64(va) : Word(64n)} ->
     {XE.Regs.get(rs0, src) == St.Val64(vb) : Word(64n)} ->
     Iv.PinnedRegs(rs0, rsp, rbp) ->
     Mc.CodeSpan(bs_of(dst, src), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) ->
     BinStep(e, rs0, xbytes, bits0, rsp, rbp, dst, bs_of(dst, src), St.Val64(vres)))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}):
  match blt alt:
    case True{} _:
      (+hvb_slot, +hstk_va) = hstk
      +hva_slot = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_va)
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_va)
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +bs_t = bs_of(Ob.Slot.reg(a), Ob.Slot.reg(b))
      +ebs_all = Equal.trans(Bs(), bs_all,
        Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
          pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
        bs_t, ebs_in,
        Equal.trans(Bs(),
          Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
            pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
          Xe.pure.bs(o => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o), pf0), bs_t,
          pure.bin2.t(ctx, d, o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, hblt), e0))
      +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ef_b = p2.fst({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)
      +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +hab = p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +ha8: {U32.is_lt(a, 8) == True{} : Bool} = u32.lt_trans(a, b, 8, hab, hblt)
      +eva: {XE.Regs.get(rs, Ob.Slot.reg(a)) == St.Val64(va) : Word(64n)} =
        (%ha8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(a)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(va) : Word(64n)};
         %ef_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva_slot)
      +evb: {XE.Regs.get(rs, Ob.Slot.reg(b)) == St.Val64(vb) : Word(64n)} =
        (%hblt : {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(b)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, b)))) == St.Val64(vb) : Word(64n)};
         %ef_b : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vb) : Word(64n)}; hvb_slot)
      +hc1: Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%ebs_all : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      use_bin(e, rs, xbytes, bits, rsp, rbp, Ob.Slot.reg(a), bs_t, St.Val64(vres),
        OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        hcore(rs, bits, Ob.Slot.reg(a), Ob.Slot.reg(b),
          St.slot_reg.lt16(a, ha8), St.slot_reg.lt16(b, hblt),
          St.slot_reg.ne_reserved(a, 4, ha8, {==}), St.slot_reg.ne_reserved(a, 5, ha8, {==}),
          St.slot_reg.ne_reserved(a, 12, ha8, {==}), St.slot_reg.ne_reserved(a, 13, ha8, {==}),
          St.slot_reg.ne_reserved(a, 14, ha8, {==}), St.slot_reg.ne_reserved(a, 15, ha8, {==}),
          St.slot_reg.ne_reserved(a, 11, ha8, {==}), eva, evb, hp, hc1),
        +k => +rs2 => +bits2 => hge1 => hle2 => hst => herip => hp2 => hres => +hother =>
          (k, (rs2, (xbytes, (bits2, (hge1, (K.le.trans(k, 3n, 24n, hle2, {==}), (hst,
            ((%Equal.sym(Bs(), bs_all, bs_t, ebs_all) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; herip),
             (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
               ((%Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), a, ef_a) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(vres) : Word(64n)};
                 %Equal.sym(Bool, U32.is_lt(a, 8), True{}, ha8) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(a)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(vres) : Word(64n)};
                 hres),
                stack_rel.of_bin(rs, rs2, xbytes, rbp, ctx, rest, a, ha8,
                  (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
                  hother, hrest)))))))))))))
    case False{} True{}:
      (_, (+hhi, (+hle, _))) = hfs
      (+hvb_slot, +hstk_va) = hstk
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +erbp = pinned.rbp(rs, rsp, rbp, hp)
      +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ef_b = p2.fst({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)
      +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +bs_ld = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11))
      +bs_f = bs_of(Ob.Slot.reg(a), 11)
      +ebs_all = Equal.trans(Bs(), bs_all,
        Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
          pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
        K.app(Word(8n), bs_ld, bs_f), ebs_in,
        Equal.trans(Bs(),
          Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
            pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
          K.app(Word(8n), bs_ld, Xe.pure.bs(o => f(Ob.Slot.reg(a), 11, o), pf1)), K.app(Word(8n), bs_ld, bs_f),
          pure.bin2.ft(ctx, d, o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, hblt, halt),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_ld, z), Xe.pure.bs(o => f(Ob.Slot.reg(a), 11, o), pf1), bs_f, e1)))
      +sp_br = code_span.app(bs_all, bs_ld, bs_f, ebs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_ld = p2.fst(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))), sp_br)
      +hc_f0 = p2.snd(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))), sp_br)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))
      +rs_rip1 = XE.Regs.set_rip(rs, rip1)
      +rs1 = XE.Regs.set(rs_rip1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs_rip1), rip1,
          St.regs.rip.set(rs_rip1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), {==}), Mc.regs.rip.set_rip(rs, rip1))
      +hp1 = pinned.set_scratch(rs_rip1, rsp, rbp, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b),
        Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Inr{{==}})
      +hstk1 = stack_rel.set_reserved(rs_rip1, xbytes, rbp, ctx, Con{va, rest}, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b),
        {==}, {==}, stack_rel.set_rip(rs, xbytes, rbp, ctx, Con{va, rest}, rip1, hstk_va))
      +hva1 = p2.fst({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, rest), hstk1)
      +hrest1 = p2.snd({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, rest), hstk1)
      +eva1: {XE.Regs.get(rs1, Ob.Slot.reg(a)) == St.Val64(va) : Word(64n)} =
        (%halt : {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(a)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(va) : Word(64n)};
         %ef_a : {Iv.SlotVal(rs1, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva1)
      +evb1: {XE.Regs.get(rs1, 11) == St.Val64(vb) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), St.Val64(vb),
          St.regs.get.set.eq(rs_rip1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, b) == St.Val64(vb) : Word(64n)};
           %ef_b : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vb) : Word(64n)}; hvb_slot))
      +hc_f: Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_f0)
      +elen: {List.length(&2, Word(8n), bs_all) == Nat.add(List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_f)) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs_ld, bs_f)),
          Nat.add(List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_f)),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_ld, bs_f), ebs_all),
          list.len.kapp(Word(8n), bs_ld, bs_f))
      use_load(e, rs, xbytes, bits, ctx, b, 11, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        step.load_slot(e, rs, xbytes, bits, ctx, b, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs, hc_ld),
        +k1 => hk1 => hst1 =>
          use_bin(e, rs1, xbytes, bits, rsp, rbp, Ob.Slot.reg(a), bs_f, St.Val64(vres),
            OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
            hcore(rs1, bits, Ob.Slot.reg(a), 11,
              St.slot_reg.lt16(a, halt), {==},
              St.slot_reg.ne_reserved(a, 4, halt, {==}), St.slot_reg.ne_reserved(a, 5, halt, {==}),
              St.slot_reg.ne_reserved(a, 12, halt, {==}), St.slot_reg.ne_reserved(a, 13, halt, {==}),
              St.slot_reg.ne_reserved(a, 14, halt, {==}), St.slot_reg.ne_reserved(a, 15, halt, {==}),
              St.slot_reg.ne_reserved(a, 11, halt, {==}), eva1, evb1, hp1, hc_f),
            +k2 => +rs2 => +bits2 => hge1 => hle2 => hst2 => herip2 => hp2 => hres => +hother =>
              (Nat.add(k1, k2), (rs2, (xbytes, (bits2,
                (nat.ge1.add_r(k1, k2, hge1),
                 (K.le.trans(Nat.add(k1, k2), 5n, 24n, nat.le.add(k1, 2n, k2, 3n, hk1, hle2), {==}),
                  (XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2), hst1, hst2),
                   (Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_f))),
                      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), herip2,
                      (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : {Word.add(64n, _, XW.U64.from_nat(List.length(&2, Word(8n), bs_f))) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)};
                       %Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_f)), elen) :
                         {Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs_f))) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
                       Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_f)))),
                    (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
                      ((%Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), a, ef_a) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(vres) : Word(64n)};
                        %Equal.sym(Bool, U32.is_lt(a, 8), True{}, halt) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(a)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(vres) : Word(64n)};
                        hres),
                       stack_rel.of_bin(rs1, rs2, xbytes, rbp, ctx, rest, a, halt,
                         (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
                         hother, hrest1))))))))))))))
    case False{} False{}:
      (_, (+hhi, (+hle, _))) = hfs
      (+hvb_slot, +hstk_va) = hstk
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +erbp = pinned.rbp(rs, rsp, rbp, hp)
      +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ef_b = p2.fst({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +hbd = p2.snd({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)
      +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +hab = p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +had = u32.lt_trans(a, b, d, hab, hbd)
      +bs_lb = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11))
      +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
      +bs_f = bs_of(3, 11)
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
      +bs_fs = K.app(Word(8n), bs_f, bs_st)
      +bs_afs = K.app(Word(8n), bs_la, bs_fs)
      +ebs_all = Equal.trans(Bs(), bs_all,
        Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
          pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
        K.app(Word(8n), bs_lb, bs_afs), ebs_in,
        Equal.trans(Bs(),
          Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
            pure.bin2(o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)),
          K.app(Word(8n), bs_lb, K.app(Word(8n), bs_la, K.app(Word(8n), Xe.pure.bs(o => f(3, 11, o), pf2), bs_st))),
          K.app(Word(8n), bs_lb, bs_afs),
          pure.bin2.ff(ctx, d, o1 => f(Ob.Slot.reg(a), Ob.Slot.reg(b), o1), o1 => f(Ob.Slot.reg(a), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, hblt, halt),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_lb, K.app(Word(8n), bs_la, K.app(Word(8n), z, bs_st))), Xe.pure.bs(o => f(3, 11, o), pf2), bs_f, e2)))
      +sp1 = code_span.app(bs_all, bs_lb, bs_afs, ebs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_lb = p2.fst(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_afs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_lb)))), sp1)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_lb)))
      +hc_afs = p2.snd(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_afs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +sp2 = Mc.code_span.split_k(bs_la, bs_fs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_afs)
      +hc_la0 = p2.fst(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_fs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs_la)))), sp2)
      +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs_la)))
      +hc_fs = p2.snd(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_fs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +sp3 = Mc.code_span.split_k(bs_f, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_fs)
      +hc_f0 = p2.fst(Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), bs_f)))), sp3)
      +rip3 = Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), bs_f)))
      +hc_st0 = p2.snd(Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp3)
      +rs_r1 = XE.Regs.set_rip(rs, rip1)
      +rs1 = XE.Regs.set(rs_r1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs_r1), rip1,
          St.regs.rip.set(rs_r1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), {==}), Mc.regs.rip.set_rip(rs, rip1))
      +hp1 = pinned.set_scratch(rs_r1, rsp, rbp, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b),
        Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Inr{{==}})
      +erbp1 = pinned.rbp(rs1, rsp, rbp, hp1)
      +hstk1 = stack_rel.set_reserved(rs_r1, xbytes, rbp, ctx, Con{va, rest}, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b),
        {==}, {==}, stack_rel.set_rip(rs, xbytes, rbp, ctx, Con{va, rest}, rip1, hstk_va))
      +hva1 = p2.fst({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, rest), hstk1)
      +hrest1 = p2.snd({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, rest), hstk1)
      +evb1: {XE.Regs.get(rs1, 11) == St.Val64(vb) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), St.Val64(vb),
          St.regs.get.set.eq(rs_r1, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, b), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, b) == St.Val64(vb) : Word(64n)};
           %ef_b : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vb) : Word(64n)}; hvb_slot))
      +hc_la: Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_la0)
      +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_la)))
      +erip2_raw: {rip2_raw == rip2 : Word(64n)} =
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs_la))), XE.Regs.rip(rs1), rip1, erip1)
      +rs_r2 = XE.Regs.set_rip(rs1, rip2_raw)
      +rs2 = XE.Regs.set(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a))
      +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs_r2), rip2,
          St.regs.rip.set(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}),
          Equal.trans(Word(64n), XE.Regs.rip(rs_r2), rip2_raw, rip2, Mc.regs.rip.set_rip(rs1, rip2_raw), erip2_raw))
      +hp2 = pinned.set_scratch(rs_r2, rsp, rbp, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a),
        Iv.pinned.set_rip(rs1, rsp, rbp, rip2_raw, hp1), Inl{{==}})
      +hrest2 = stack_rel.set_reserved(rs_r2, xbytes, rbp, ctx, rest, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a),
        {==}, {==}, stack_rel.set_rip(rs1, xbytes, rbp, ctx, rest, rip2_raw, hrest1))
      +eva2: {XE.Regs.get(rs2, 3) == St.Val64(va) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 3), Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), St.Val64(va),
          St.regs.get.set.eq(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {Iv.SlotVal(rs1, xbytes, _, ctx, a) == St.Val64(va) : Word(64n)};
           %ef_a : {Iv.SlotVal(rs1, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva1))
      +evb2: {XE.Regs.get(rs2, 11) == St.Val64(vb) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs_r2, 11), St.Val64(vb),
          St.regs.get.set.ne(rs_r2, 3, 11, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs_r2, 11), XE.Regs.get(rs1, 11), St.Val64(vb),
            St.regs.get.set_rip(rs1, 11, rip2_raw), evb1))
      +hc_f: Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_f0)
      +l_lb = List.length(&2, Word(8n), bs_lb)
      +l_la = List.length(&2, Word(8n), bs_la)
      +l_f = List.length(&2, Word(8n), bs_f)
      +l_st = List.length(&2, Word(8n), bs_st)
      +l_fs = List.length(&2, Word(8n), bs_fs)
      +l_afs = List.length(&2, Word(8n), bs_afs)
      +l_all = List.length(&2, Word(8n), bs_all)
      +el_fs = list.len.kapp(Word(8n), bs_f, bs_st)
      +el_afs = list.len.kapp(Word(8n), bs_la, bs_fs)
      +el_all: {l_all == Nat.add(l_lb, l_afs) : Nat} =
        Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_lb, bs_afs)), Nat.add(l_lb, l_afs),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_lb, bs_afs), ebs_all), list.len.kapp(Word(8n), bs_lb, bs_afs))
      use_load(e, rs, xbytes, bits, ctx, b, 11, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        step.load_slot(e, rs, xbytes, bits, ctx, b, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs, hc_lb),
        +k1 => hk1 => hst1 =>
          use_load(e, rs1, xbytes, bits, ctx, a, 3, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
            step.load_slot(e, rs1, xbytes, bits, ctx, a, 3, {==}, {==}, {==},
              (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
              (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
              cs, hc_la),
            +k2 => hk2 => hst2 =>
              use_bin(e, rs2, xbytes, bits, rsp, rbp, 3, bs_f, St.Val64(vres),
                OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
                hcore(rs2, bits, 3, 11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, eva2, evb2, hp2, hc_f),
                +k3 => +rs3 => +bits3 => hge3 => hk3 => hst3 => +herip3_raw => hp3 => hres3 => +hother3 =>
                  use_store(e, rs3, xbytes, bits3, ctx, a, 3, rsp, rbp, rest, vres,
                    OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
                    step.store_slot(e, rs3, xbytes, bits3, ctx, a, 3, rsp, rbp, rest, vres, {==}, ef_a,
                      (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
                      hres3, hfs, spills_fit.slot(ctx, d, a, had, hsf), hp3,
                      stack_rel.of_regs(rs2, rs3, xbytes, rbp, ctx, rest, hother3, hrest2),
                      cs,
                      (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3,
                         Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_f)), rip3,
                           herip3_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_f)), XE.Regs.rip(rs2), rip2, erip2))) :
                         Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_st0)),
                    +k4 => +rs4 => +xb4 => hk4 => hst4 => herip4_raw => hp4 => hbel4 => hstk4 =>
                      (Nat.add(k1, Nat.add(k2, Nat.add(k3, k4))), (rs4, (xb4, (bits3,
                        (nat.ge1.add_r(k1, Nat.add(k2, Nat.add(k3, k4)), nat.ge1.add_r(k2, Nat.add(k3, k4), nat.ge1.add_l(k3, k4, hge3))),
                         (K.le.trans(Nat.add(k1, Nat.add(k2, Nat.add(k3, k4))), 9n, 24n,
                            nat.le.add(k1, 2n, Nat.add(k2, Nat.add(k3, k4)), 7n, hk1, nat.le.add(k2, 2n, Nat.add(k3, k4), 5n, hk2, nat.le.add(k3, 3n, k4, 2n, hk3, hk4))), {==}),
                          (XSt.steps.trans(k1, Nat.add(k2, Nat.add(k3, k4)), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs4, xb4, bits3), hst1,
                             XSt.steps.trans(k2, Nat.add(k3, k4), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs4, xb4, bits3), hst2,
                               XSt.steps.trans(k3, k4, Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits3), Mc.StateOf(e, rs4, xb4, bits3), hst3, hst4))),
                           (Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip3, XW.U64.from_nat(l_st)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                              Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(l_st)), Word.add(64n, rip3, XW.U64.from_nat(l_st)),
                                herip4_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_st)), XE.Regs.rip(rs3), rip3,
                                  Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_f)), rip3,
                                    herip3_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_f)), XE.Regs.rip(rs2), rip2, erip2)))),
                              Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(l_st)), Word.add(64n, rip2, XW.U64.from_nat(l_fs)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                (%Equal.sym(Nat, l_fs, Nat.add(l_f, l_st), el_fs) : {Word.add(64n, rip3, XW.U64.from_nat(l_st)) == Word.add(64n, rip2, XW.U64.from_nat(_)) : Word(64n)};
                                 Mc.add.rip.assoc(rip2, l_f, l_st)),
                                Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(l_fs)), Word.add(64n, rip1, XW.U64.from_nat(l_afs)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                  (%Equal.sym(Nat, l_afs, Nat.add(l_la, l_fs), el_afs) : {Word.add(64n, rip2, XW.U64.from_nat(l_fs)) == Word.add(64n, rip1, XW.U64.from_nat(_)) : Word(64n)};
                                   Mc.add.rip.assoc(rip1, l_la, l_fs)),
                                  (%Equal.sym(Nat, l_all, Nat.add(l_lb, l_afs), el_all) : {Word.add(64n, rip1, XW.U64.from_nat(l_afs)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
                                   Mc.add.rip.assoc(XE.Regs.rip(rs), l_lb, l_afs))))),
                            (hp4, (hbel4, hstk4))))))))))))))

def step.bin2(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +va: Sx.Wasm.Value, +vb: Sx.Wasm.Value, +vres: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  -f: U32 -> U32 -> Ob.Out -> Ob.Out,
  bs_of: U32 -> U32 -> Bs(),
  pf0: Xe.Pure(o => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o)),
  pf1: Xe.Pure(o => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o)),
  pf2: Xe.Pure(o => f(3, 11, o)),
  +e0: {Xe.pure.bs(o => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o), pf0) == bs_of(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1))) : Bs()},
  +e1: {Xe.pure.bs(o => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o), pf1) == bs_of(Ob.Slot.reg(U32.sub(d, 2)), 11) : Bs()},
  +e2: {Xe.pure.bs(o => f(3, 11, o), pf2) == bs_of(3, 11) : Bs()},
  +bs_in: Bs(),
  +ebs_in: {bs_in == Xe.pure.bs(o => Bin2.out(o1 => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o1),
             o1 => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o1), o1 => f(3, 11, o1), ctx, d, o),
             pure.bin2(o1 => f(Ob.Slot.reg(U32.sub(d, 2)), Ob.Slot.reg(U32.sub(d, 1)), o1),
               o1 => f(Ob.Slot.reg(U32.sub(d, 2)), 11, o1), o1 => f(3, 11, o1), pf0, pf1, pf2, ctx, d)) : Bs()},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{vb, Con{va, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_in, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  hcore: @+rs0: XE.Regs -> @+bits0: List<&2, Bool> -> @+dst: U32 -> @+src: U32 ->
    ({U32.is_lt(dst, 16) == True{} : Bool} -> {U32.is_lt(src, 16) == True{} : Bool} ->
     {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
     {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
     {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
     {U32.is_eq(dst, 11) == False{} : Bool} ->
     {XE.Regs.get(rs0, dst) == St.Val64(va) : Word(64n)} ->
     {XE.Regs.get(rs0, src) == St.Val64(vb) : Word(64n)} ->
     Iv.PinnedRegs(rs0, rsp, rbp) ->
     Mc.CodeSpan(bs_of(dst, src), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) ->
     BinStep(e, rs0, xbytes, bits0, rsp, rbp, dst, bs_of(dst, src), St.Val64(vres)))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_in, Con{vres, rest}):
  step.bin2.go(U32.is_lt(U32.sub(d, 1), 8), U32.is_lt(U32.sub(d, 2), 8), e, rs, xbytes, bits, ctx, d, rsp, rbp,
    va, vb, vres, rest, f, bs_of, pf0, pf1, pf2, e0, e1, e2, bs_in, ebs_in, {==}, {==}, hd_len, hfs, hsf, hp, hstk, cs, hc, hcore)

# Constructors for SlotRegsEx
def slot_eq_at.of.if(eq: Bool, +rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +j: U32,
  +heq: {U32.is_eq(Ob.Slot.reg(j), dst) == eq : Bool},
  h: {U32.is_eq(Ob.Slot.reg(j), dst) == False{} : Bool} -> {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)}) ->
  SlotEqAt(rs0, rs1, dst, j):
  match eq:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(Ob.Slot.reg(j), dst), True{}, heq) :
        Bool.pick(Data, _, Unit, {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)})
      Unit{}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(Ob.Slot.reg(j), dst), False{}, heq) :
        Bool.pick(Data, _, Unit, {XE.Regs.get(rs1, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)})
      h(heq)

def slot_regs_ex.of_set(+rs: XE.Regs, +rs_mid: XE.Regs, +dst: U32, +val: Word(64n), +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +heq: SlotRegsEx(rs, rs_mid, 3)) -> SlotRegsEx(rs, XE.Regs.set(rs_mid, dst, val), dst):
  (slot_eq_at.of.if(U32.is_eq(0, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 0, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 0), XE.Regs.get(rs_mid, 0), XE.Regs.get(rs, 0),
       St.regs.get.set.ne(rs_mid, dst, 0, val, hd, {==}, u32.ne.sym(0, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 0, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(1, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 1, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 1), XE.Regs.get(rs_mid, 1), XE.Regs.get(rs, 1),
       St.regs.get.set.ne(rs_mid, dst, 1, val, hd, {==}, u32.ne.sym(1, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 1, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(2, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 2, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 2), XE.Regs.get(rs_mid, 2), XE.Regs.get(rs, 2),
       St.regs.get.set.ne(rs_mid, dst, 2, val, hd, {==}, u32.ne.sym(2, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 2, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(6, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 3, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 6), XE.Regs.get(rs_mid, 6), XE.Regs.get(rs, 6),
       St.regs.get.set.ne(rs_mid, dst, 6, val, hd, {==}, u32.ne.sym(6, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 3, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(7, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 4, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 7), XE.Regs.get(rs_mid, 7), XE.Regs.get(rs, 7),
       St.regs.get.set.ne(rs_mid, dst, 7, val, hd, {==}, u32.ne.sym(7, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 4, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(8, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 5, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 8), XE.Regs.get(rs_mid, 8), XE.Regs.get(rs, 8),
       St.regs.get.set.ne(rs_mid, dst, 8, val, hd, {==}, u32.ne.sym(8, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 5, {==}, {==}, heq))),
  (slot_eq_at.of.if(U32.is_eq(9, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 6, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 9), XE.Regs.get(rs_mid, 9), XE.Regs.get(rs, 9),
       St.regs.get.set.ne(rs_mid, dst, 9, val, hd, {==}, u32.ne.sym(9, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 6, {==}, {==}, heq))),
   slot_eq_at.of.if(U32.is_eq(10, dst), rs, XE.Regs.set(rs_mid, dst, val), dst, 7, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs_mid, dst, val), 10), XE.Regs.get(rs_mid, 10), XE.Regs.get(rs, 10),
       St.regs.get.set.ne(rs_mid, dst, 10, val, hd, {==}, u32.ne.sym(10, dst, hne)), slot_regs_ex.get(rs, rs_mid, 3, 7, {==}, {==}, heq))))))))))

def slot_regs_eq.refl(+rs: XE.Regs) -> SlotRegsEx(rs, rs, 3):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))

def slot_regs_eq.set_rip(+rs0: XE.Regs, +rs: XE.Regs, +rip: Word(64n), h: SlotRegsEx(rs0, rs, 3)) ->
  SlotRegsEx(rs0, XE.Regs.set_rip(rs, rip), 3):
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, h7))))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 0), XE.Regs.get(rs, 0), XE.Regs.get(rs0, 0), St.regs.get.set_rip(rs, 0, rip), h0),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 1), XE.Regs.get(rs, 1), XE.Regs.get(rs0, 1), St.regs.get.set_rip(rs, 1, rip), h1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 2), XE.Regs.get(rs, 2), XE.Regs.get(rs0, 2), St.regs.get.set_rip(rs, 2, rip), h2),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 6), XE.Regs.get(rs, 6), XE.Regs.get(rs0, 6), St.regs.get.set_rip(rs, 6, rip), h3),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 7), XE.Regs.get(rs, 7), XE.Regs.get(rs0, 7), St.regs.get.set_rip(rs, 7, rip), h4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 8), XE.Regs.get(rs, 8), XE.Regs.get(rs0, 8), St.regs.get.set_rip(rs, 8, rip), h5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 9), XE.Regs.get(rs, 9), XE.Regs.get(rs0, 9), St.regs.get.set_rip(rs, 9, rip), h6),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 10), XE.Regs.get(rs, 10), XE.Regs.get(rs0, 10), St.regs.get.set_rip(rs, 10, rip), h7))))))))

def slot_regs_eq.set_flags(+rs0: XE.Regs, +rs: XE.Regs, +fl: XW.Flags, h: SlotRegsEx(rs0, rs, 3)) ->
  SlotRegsEx(rs0, XE.Regs.set_flags(rs, fl), 3):
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, h7))))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 0), XE.Regs.get(rs, 0), XE.Regs.get(rs0, 0), St.regs.get.set_flags(rs, 0, fl), h0),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 1), XE.Regs.get(rs, 1), XE.Regs.get(rs0, 1), St.regs.get.set_flags(rs, 1, fl), h1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 2), XE.Regs.get(rs, 2), XE.Regs.get(rs0, 2), St.regs.get.set_flags(rs, 2, fl), h2),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 6), XE.Regs.get(rs, 6), XE.Regs.get(rs0, 6), St.regs.get.set_flags(rs, 6, fl), h3),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 7), XE.Regs.get(rs, 7), XE.Regs.get(rs0, 7), St.regs.get.set_flags(rs, 7, fl), h4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 8), XE.Regs.get(rs, 8), XE.Regs.get(rs0, 8), St.regs.get.set_flags(rs, 8, fl), h5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 9), XE.Regs.get(rs, 9), XE.Regs.get(rs0, 9), St.regs.get.set_flags(rs, 9, fl), h6),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 10), XE.Regs.get(rs, 10), XE.Regs.get(rs0, 10), St.regs.get.set_flags(rs, 10, fl), h7))))))))

def slot_regs_ex.set_flags(+rs0: XE.Regs, +rs: XE.Regs, +dst: U32, +fl: XW.Flags, +h: SlotRegsEx(rs0, rs, dst)) ->
  SlotRegsEx(rs0, XE.Regs.set_flags(rs, fl), dst):
  (slot_eq_at.of.if(U32.is_eq(0, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 0, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 0), XE.Regs.get(rs, 0), XE.Regs.get(rs0, 0), St.regs.get.set_flags(rs, 0, fl), slot_regs_ex.get(rs0, rs, dst, 0, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(1, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 1, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 1), XE.Regs.get(rs, 1), XE.Regs.get(rs0, 1), St.regs.get.set_flags(rs, 1, fl), slot_regs_ex.get(rs0, rs, dst, 1, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(2, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 2, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 2), XE.Regs.get(rs, 2), XE.Regs.get(rs0, 2), St.regs.get.set_flags(rs, 2, fl), slot_regs_ex.get(rs0, rs, dst, 2, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(6, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 3, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 6), XE.Regs.get(rs, 6), XE.Regs.get(rs0, 6), St.regs.get.set_flags(rs, 6, fl), slot_regs_ex.get(rs0, rs, dst, 3, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(7, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 4, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 7), XE.Regs.get(rs, 7), XE.Regs.get(rs0, 7), St.regs.get.set_flags(rs, 7, fl), slot_regs_ex.get(rs0, rs, dst, 4, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(8, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 5, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 8), XE.Regs.get(rs, 8), XE.Regs.get(rs0, 8), St.regs.get.set_flags(rs, 8, fl), slot_regs_ex.get(rs0, rs, dst, 5, {==}, hne, h))),
  (slot_eq_at.of.if(U32.is_eq(9, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 6, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 9), XE.Regs.get(rs, 9), XE.Regs.get(rs0, 9), St.regs.get.set_flags(rs, 9, fl), slot_regs_ex.get(rs0, rs, dst, 6, {==}, hne, h))),
   slot_eq_at.of.if(U32.is_eq(10, dst), rs0, XE.Regs.set_flags(rs, fl), dst, 7, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 10), XE.Regs.get(rs, 10), XE.Regs.get(rs0, 10), St.regs.get.set_flags(rs, 10, fl), slot_regs_ex.get(rs0, rs, dst, 7, {==}, hne, h))))))))))

def slot_regs_eq.set_reserved(+rs0: XE.Regs, +rs: XE.Regs, +r: U32, +v: Word(64n),
  +hr: {U32.is_lt(r, 16) == True{} : Bool}, +hres: {St.IsReserved(r) == True{} : Bool}, h: SlotRegsEx(rs0, rs, 3)) ->
  SlotRegsEx(rs0, XE.Regs.set(rs, r, v), 3):
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, h7))))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 0), XE.Regs.get(rs, 0), XE.Regs.get(rs0, 0), St.regs.get.set.ne(rs, r, 0, v, hr, {==}, u32.ne.sym(0, r, St.slot_reg.ne_reserved(0, r, {==}, hres))), h0),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 1), XE.Regs.get(rs, 1), XE.Regs.get(rs0, 1), St.regs.get.set.ne(rs, r, 1, v, hr, {==}, u32.ne.sym(1, r, St.slot_reg.ne_reserved(1, r, {==}, hres))), h1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 2), XE.Regs.get(rs, 2), XE.Regs.get(rs0, 2), St.regs.get.set.ne(rs, r, 2, v, hr, {==}, u32.ne.sym(2, r, St.slot_reg.ne_reserved(2, r, {==}, hres))), h2),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 6), XE.Regs.get(rs, 6), XE.Regs.get(rs0, 6), St.regs.get.set.ne(rs, r, 6, v, hr, {==}, u32.ne.sym(6, r, St.slot_reg.ne_reserved(3, r, {==}, hres))), h3),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 7), XE.Regs.get(rs, 7), XE.Regs.get(rs0, 7), St.regs.get.set.ne(rs, r, 7, v, hr, {==}, u32.ne.sym(7, r, St.slot_reg.ne_reserved(4, r, {==}, hres))), h4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 8), XE.Regs.get(rs, 8), XE.Regs.get(rs0, 8), St.regs.get.set.ne(rs, r, 8, v, hr, {==}, u32.ne.sym(8, r, St.slot_reg.ne_reserved(5, r, {==}, hres))), h5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 9), XE.Regs.get(rs, 9), XE.Regs.get(rs0, 9), St.regs.get.set.ne(rs, r, 9, v, hr, {==}, u32.ne.sym(9, r, St.slot_reg.ne_reserved(6, r, {==}, hres))), h6),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 10), XE.Regs.get(rs, 10), XE.Regs.get(rs0, 10), St.regs.get.set.ne(rs, r, 10, v, hr, {==}, u32.ne.sym(10, r, St.slot_reg.ne_reserved(7, r, {==}, hres))), h7))))))))

# Helper to build BinStep from a single 1-step reg-write + set_flags + set_rip instruction
def binstep.one(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +bits2: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +len: Nat, +fl: XW.Flags, +val: Word(64n), +vres: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +elen: {List.length(&2, Word(8n), bs) == len : Nat},
  +eval: {val == vres : Word(64n)},
  +hst: XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
          Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), fl), dst, val), xbytes, bits2))) ->
  BinStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rsf = XE.Regs.set_flags(rs1, fl)
  +rs2 = XE.Regs.set(rsf, dst, val)
  +erip: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs), len, elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rsf), rip1,
       St.regs.rip.set(rsf, dst, val, hd),
       Equal.trans(Word(64n), XE.Regs.rip(rsf), XE.Regs.rip(rs1), rip1, St.regs.rip.set_flags(rs1, fl), Mc.regs.rip.set_rip(rs, rip1))))
  +hp2 = Iv.pinned.set_reg_other(rsf, rsp, rbp, dst, val,
    Iv.pinned.set_flags(rs1, rsp, rbp, fl, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp)), hd, hne4, hne5, hne12, hne13, hne14, hne15)
  +hget: {XE.Regs.get(rs2, dst) == vres : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), val, vres, St.regs.get.set.eq(rsf, dst, val, hd), eval)
  (1n, (rs2, (bits2, ({==}, ({==}, (hst, (erip, (hp2, (hget,
    slot_regs_ex.of_set(rs, rsf, dst, val, hd,
      slot_regs_eq.set_flags(rs, rs1, fl, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))))))))))))

# Same for set_flags(set(set_rip(rs), dst, val), fl) order (imul64, imul32)
def binstep.one.sf(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +bits2: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +len: Nat, +fl: XW.Flags, +val: Word(64n), +vres: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +elen: {List.length(&2, Word(8n), bs) == len : Nat},
  +eval: {val == vres : Word(64n)},
  +hst: XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
          Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), dst, val), fl), xbytes, bits2))) ->
  BinStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rsd = XE.Regs.set(rs1, dst, val)
  +rs2 = XE.Regs.set_flags(rsd, fl)
  +erip: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs), len, elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rsd), rip1,
       St.regs.rip.set_flags(rsd, fl),
       Equal.trans(Word(64n), XE.Regs.rip(rsd), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, dst, val, hd), Mc.regs.rip.set_rip(rs, rip1))))
  +hp2 = Iv.pinned.set_flags(rsd, rsp, rbp, fl,
    Iv.pinned.set_reg_other(rs1, rsp, rbp, dst, val, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), hd, hne4, hne5, hne12, hne13, hne14, hne15))
  +hget: {XE.Regs.get(rs2, dst) == vres : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), XE.Regs.get(rsd, dst), vres,
      St.regs.get.set_flags(rsd, dst, fl), Equal.trans(Word(64n), XE.Regs.get(rsd, dst), val, vres, St.regs.get.set.eq(rs1, dst, val, hd), eval))
  (1n, (rs2, (bits2, ({==}, ({==}, (hst, (erip, (hp2, (hget,
    slot_regs_ex.set_flags(rs, rsd, dst, fl,
      slot_regs_ex.of_set(rs, rs1, dst, val, hd, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))))))))))))

# 4.4 Section 4B opcode families: bin64, bin32, mul64, mul32, cmp

def step.emit.bin64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +wres: Word(64n), +fl: XW.Flags, +rest: List<&2, Sx.Wasm.Value>,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hev: {XE.Alu.eval64(aop, wa, wb) == XE.AluRes{wres, fl, True{}} : XE.AluRes},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.bin64(op, ctx, d, o), Xe.pure.bin64(op, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.bin64(op, ctx, d, o), Xe.pure.bin64(op, ctx, d)), Con{Sx.Wasm.Value.i64{wres}, rest}):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  step.bin2(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{wa}, Sx.Wasm.Value.i64{wb}, Sx.Wasm.Value.i64{wres}, rest,
    +dst => +src => o => Ob.X.rr64(op, dst, src, o),
    +dst => +src => Xe.pure.bs(o => Ob.X.rr64(op, dst, src, o), Xe.pure.rr64(op, dst, src)),
    Xe.pure.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.rr64(op, Ob.Slot.reg(a), 11), Xe.pure.rr64(op, 3, 11),
    {==}, {==}, {==},
    Xe.pure.bs(o => Ob.Emit.bin64(op, ctx, d, o), Xe.pure.bin64(op, ctx, d)),
    pure.bs.uniq(o => Ob.Emit.bin64(op, ctx, d, o), Xe.pure.bin64(op, ctx, d),
      pure.bin2(o => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.rr64(op, Ob.Slot.reg(a), 11, o), o => Ob.X.rr64(op, 3, 11, o),
        Xe.pure.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.rr64(op, Ob.Slot.reg(a), 11), Xe.pure.rr64(op, 3, 11), ctx, d)),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +src => +hd => +hs => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => _ => eva => evb => +hp0 => hc0 =>
      binstep.one(e, rs0, xbytes, bits0, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.rr64(op, dst, src, o), Xe.pure.rr64(op, dst, src)), 3n, fl, wres, wres,
        hd, hne4, hne5, hne12, hne13, hne14, hne15, hp0, {==}, {==},
        step.alu64.w(e, rs0, xbytes, bits0, op, aop, dst, src, wres, fl, hop,
          (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), wa, eva) : {XE.Alu.eval64(aop, _, XE.Regs.get(rs0, src)) == XE.AluRes{wres, fl, True{}} : XE.AluRes};
           %Equal.sym(Word(64n), XE.Regs.get(rs0, src), wb, evb) : {XE.Alu.eval64(aop, wa, _) == XE.AluRes{wres, fl, True{}} : XE.AluRes}; hev),
          hd, hs, cs, hc0)))

def lo32.pad32(+w: Word(32n)) -> {XW.U64.lo32(Sd.Word.pad(32n, 32n, w)) == w : Word(32n)}:
  Equal.trans(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, w)), XW.U64.lo32(Sd.Word.cat(32n, 32n, w, Word.zero(32n))), w,
    Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), Sd.Word.pad(32n, 32n, w), Sd.Word.cat(32n, 32n, w, Word.zero(32n)), W.pad.cat(32n, 32n, w)),
    X.lo.cat(w, Word.zero(32n)))

def zext32.pad32(+w: Word(32n)) -> {XW.U64.zext32(Sd.Word.pad(32n, 32n, w)) == Sd.Word.pad(32n, 32n, w) : Word(64n)}:
  Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z), XW.U64.lo32(Sd.Word.pad(32n, 32n, w)), w, lo32.pad32(w))

def val64.i32(u: U32) -> {St.Val64(Sx.Wasm.Value.i32{u}) == Sd.Word.pad(32n, 32n, H.bits(u)) : Word(64n)}:
  match u:
    case U32{_}: {==}

def regs.flags.set_flags(rs: XE.Regs, +fl: XW.Flags) -> {XE.Regs.flags(XE.Regs.set_flags(rs, fl)) == fl : XW.Flags}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def step.emit.bin32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +ua: U32, +ub: U32, +ures: U32, +fl: XW.Flags, +rest: List<&2, Sx.Wasm.Value>,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  +hev: {XE.Alu.eval32.go(aop, H.bits(ua), H.bits(ub)) == XE.AluRes{Sd.Word.pad(32n, 32n, H.bits(ures)), fl, True{}} : XE.AluRes},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{ub}, Con{Sx.Wasm.Value.i32{ua}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.bin32(op, ctx, d, o), Xe.pure.bin32(op, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.bin32(op, ctx, d, o), Xe.pure.bin32(op, ctx, d)), Con{Sx.Wasm.Value.i32{ures}, rest}):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +vr = Sd.Word.pad(32n, 32n, H.bits(ures))
  +eva_p = val64.i32(ua)
  +evb_p = val64.i32(ub)
  +evr_p = val64.i32(ures)
  step.bin2(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i32{ua}, Sx.Wasm.Value.i32{ub}, Sx.Wasm.Value.i32{ures}, rest,
    +dst => +src => o => Ob.X.rr32(op, dst, src, o),
    +dst => +src => Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)),
    Xe.pure.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.rr32(op, Ob.Slot.reg(a), 11), Xe.pure.rr32(op, 3, 11),
    {==}, {==}, {==},
    Xe.pure.bs(o => Ob.Emit.bin32(op, ctx, d, o), Xe.pure.bin32(op, ctx, d)),
    pure.bs.uniq(o => Ob.Emit.bin32(op, ctx, d, o), Xe.pure.bin32(op, ctx, d),
      pure.bin2(o => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.rr32(op, Ob.Slot.reg(a), 11, o), o => Ob.X.rr32(op, 3, 11, o),
        Xe.pure.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.rr32(op, Ob.Slot.reg(a), 11), Xe.pure.rr32(op, 3, 11), ctx, d)),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +src => +hd => +hs => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => _ => eva => evb => +hp0 => hc0 =>
      binstep.one(e, rs0, xbytes, bits0, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)),
        Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n), fl, XW.U64.zext32(vr), St.Val64(Sx.Wasm.Value.i32{ures}),
        hd, hne4, hne5, hne12, hne13, hne14, hne15, hp0, len.rr32(op, dst, src),
        Equal.trans(Word(64n), XW.U64.zext32(vr), vr, St.Val64(Sx.Wasm.Value.i32{ures}), zext32.pad32(H.bits(ures)), Equal.sym(Word(64n), St.Val64(Sx.Wasm.Value.i32{ures}), vr, evr_p)),
        step.alu32.w(e, rs0, xbytes, bits0, op, aop, dst, src, vr, fl, hop, hnr,
          (%Equal.sym(Word(32n), XW.U64.lo32(XE.Regs.get(rs0, dst)), H.bits(ua),
              Equal.trans(Word(32n), XW.U64.lo32(XE.Regs.get(rs0, dst)), XW.U64.lo32(Sd.Word.pad(32n, 32n, H.bits(ua))), H.bits(ua),
                Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs0, dst), Sd.Word.pad(32n, 32n, H.bits(ua)),
                  Equal.trans(Word(64n), XE.Regs.get(rs0, dst), St.Val64(Sx.Wasm.Value.i32{ua}), Sd.Word.pad(32n, 32n, H.bits(ua)), eva, eva_p)),
                lo32.pad32(H.bits(ua)))) :
             {XE.Alu.eval32.go(aop, _, XW.U64.lo32(XE.Regs.get(rs0, src))) == XE.AluRes{vr, fl, True{}} : XE.AluRes};
           %Equal.sym(Word(32n), XW.U64.lo32(XE.Regs.get(rs0, src)), H.bits(ub),
              Equal.trans(Word(32n), XW.U64.lo32(XE.Regs.get(rs0, src)), XW.U64.lo32(Sd.Word.pad(32n, 32n, H.bits(ub))), H.bits(ub),
                Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs0, src), Sd.Word.pad(32n, 32n, H.bits(ub)),
                  Equal.trans(Word(64n), XE.Regs.get(rs0, src), St.Val64(Sx.Wasm.Value.i32{ub}), Sd.Word.pad(32n, 32n, H.bits(ub)), evb, evb_p)),
                lo32.pad32(H.bits(ub)))) :
             {XE.Alu.eval32.go(aop, H.bits(ua), _) == XE.AluRes{vr, fl, True{}} : XE.AluRes}; hev),
          hd, hs, cs, hc0)))

def binstep.imul64.of(+e: Mc.Env, +rs0: XE.Regs, +xbytes: XM.Bytes, +bits0: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +src: U32, +wa: Word(64n), +wb: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  eva: {XE.Regs.get(rs0, dst) == wa : Word(64n)}, evb: {XE.Regs.get(rs0, src) == wb : Word(64n)},
  +hp0: Iv.PinnedRegs(rs0, rsp, rbp),
  +res: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs0, xbytes, bits0),
      Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs0, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n))), dst, Word.mul(64n, XE.Regs.get(rs0, dst), XE.Regs.get(rs0, src))), fl), xbytes, bits2))>>) ->
  BinStep(e, rs0, xbytes, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imul64(dst, src, o), Xe.pure.imul64(dst, src)), Word.mul(64n, wa, wb)):
  (+fl, (+bits2, +hst)) = res
  binstep.one.sf(e, rs0, xbytes, bits0, bits2, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imul64(dst, src, o), Xe.pure.imul64(dst, src)), 4n,
    fl, Word.mul(64n, XE.Regs.get(rs0, dst), XE.Regs.get(rs0, src)), Word.mul(64n, wa, wb),
    hd, hne4, hne5, hne12, hne13, hne14, hne15, hp0, {==},
    (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), wa, eva) : {Word.mul(64n, _, XE.Regs.get(rs0, src)) == Word.mul(64n, wa, wb) : Word(64n)};
     %Equal.sym(Word(64n), XE.Regs.get(rs0, src), wb, evb) : {Word.mul(64n, wa, _) == Word.mul(64n, wa, wb) : Word(64n)}; {==}),
    hst)

def step.emit.mul64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d)), Con{Sx.Wasm.Value.i64{Word.mul(64n, wa, wb)}, rest}):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  step.bin2(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{wa}, Sx.Wasm.Value.i64{wb}, Sx.Wasm.Value.i64{Word.mul(64n, wa, wb)}, rest,
    +dst => +src => o => Ob.X.imul64(dst, src, o),
    +dst => +src => Xe.pure.bs(o => Ob.X.imul64(dst, src, o), Xe.pure.imul64(dst, src)),
    Xe.pure.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.imul64(Ob.Slot.reg(a), 11), Xe.pure.imul64(3, 11),
    {==}, {==}, {==},
    Xe.pure.bs(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d)),
    pure.bs.uniq(o => Ob.Emit.mul64(ctx, d, o), Xe.pure.mul64(ctx, d),
      pure.bin2(o => Ob.X.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.imul64(Ob.Slot.reg(a), 11, o), o => Ob.X.imul64(3, 11, o),
        Xe.pure.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.imul64(Ob.Slot.reg(a), 11), Xe.pure.imul64(3, 11), ctx, d)),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +src => +hd => +hs => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => _ => eva => evb => +hp0 => hc0 =>
      binstep.imul64.of(e, rs0, xbytes, bits0, rsp, rbp, dst, src, wa, wb, hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, evb, hp0,
        Mc.step.imul64(e, rs0, xbytes, bits0, dst, src, hd, hs, cs, hc0)))

def binstep.imul32.of(+e: Mc.Env, +rs0: XE.Regs, +xbytes: XM.Bytes, +bits0: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +src: U32, +xa: Word(32n), +xb: Word(32n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  eva: {XE.Regs.get(rs0, dst) == Sd.Word.pad(32n, 32n, xa) : Word(64n)}, evb: {XE.Regs.get(rs0, src) == Sd.Word.pad(32n, 32n, xb) : Word(64n)},
  +hp0: Iv.PinnedRegs(rs0, rsp, rbp),
  +res: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs0, xbytes, bits0),
      Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs0, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n)))),
        dst, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs0, dst), XW.U64.zext32(XE.Regs.get(rs0, src))))), fl), xbytes, bits2))>>) ->
  BinStep(e, rs0, xbytes, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)), Sd.Word.pad(32n, 32n, Word.mul(32n, xa, xb))):
  (+fl, (+bits2, +hst)) = res
  binstep.one.sf(e, rs0, xbytes, bits0, bits2, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)),
    Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n),
    fl, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs0, dst), XW.U64.zext32(XE.Regs.get(rs0, src)))), Sd.Word.pad(32n, 32n, Word.mul(32n, xa, xb)),
    hd, hne4, hne5, hne12, hne13, hne14, hne15, hp0, len.imul32(dst, src),
    (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), Sd.Word.pad(32n, 32n, xa), eva) :
       {XW.U64.zext32(Word.mul(64n, _, XW.U64.zext32(XE.Regs.get(rs0, src)))) == Sd.Word.pad(32n, 32n, Word.mul(32n, xa, xb)) : Word(64n)};
     %Equal.sym(Word(64n), XE.Regs.get(rs0, src), Sd.Word.pad(32n, 32n, xb), evb) :
       {XW.U64.zext32(Word.mul(64n, Sd.Word.pad(32n, 32n, xa), XW.U64.zext32(_))) == Sd.Word.pad(32n, 32n, Word.mul(32n, xa, xb)) : Word(64n)};
     %Equal.sym(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, xb)), Sd.Word.pad(32n, 32n, xb), zext32.pad32(xb)) :
       {XW.U64.zext32(Word.mul(64n, Sd.Word.pad(32n, 32n, xa), _)) == Sd.Word.pad(32n, 32n, Word.mul(32n, xa, xb)) : Word(64n)};
     mul32.eq(xa, xb)),
    hst)

def step.emit.mul32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +xa: Word(32n), +xb: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xb}}, Con{Sx.Wasm.Value.i32{U32{xa}}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d)), Con{Sx.Wasm.Value.i32{U32{Word.mul(32n, xa, xb)}}, rest}):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  step.bin2(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i32{U32{xa}}, Sx.Wasm.Value.i32{U32{xb}}, Sx.Wasm.Value.i32{U32{Word.mul(32n, xa, xb)}}, rest,
    +dst => +src => o => Ob.X.imul32(dst, src, o),
    +dst => +src => Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)),
    Xe.pure.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.imul32(Ob.Slot.reg(a), 11), Xe.pure.imul32(3, 11),
    {==}, {==}, {==},
    Xe.pure.bs(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d)),
    pure.bs.uniq(o => Ob.Emit.mul32(ctx, d, o), Xe.pure.mul32(ctx, d),
      pure.bin2(o => Ob.X.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.imul32(Ob.Slot.reg(a), 11, o), o => Ob.X.imul32(3, 11, o),
        Xe.pure.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.imul32(Ob.Slot.reg(a), 11), Xe.pure.imul32(3, 11), ctx, d)),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +src => +hd => +hs => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => _ => eva => evb => +hp0 => hc0 =>
      binstep.imul32.of(e, rs0, xbytes, bits0, rsp, rbp, dst, src, xa, xb, hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, evb, hp0,
        Mc.step.imul32(e, rs0, xbytes, bits0, dst, src, hd, hs, cs, hc0)))

# Compare + setcc helpers
def setcc.val64(b: Bool) -> {XE.Exec.setcc.byte(b) == St.Val64(Ex.Wasm.bool(b)) : Word(64n)}:
  match b:
    case False{}: {==}
    case True{}: {==}

def cmp.ge_u.go(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp.ge_u(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == In.Int.is_ge_u(64n, a, b) : Bool}:
  cmp.ge_u.go(Word.cmp(64n, a, b))

def dec.op.cmp(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(57)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.cmp{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def binstep.cmp(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cc: U32, +cond: XW.Cond, +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +src: U32,
  +wa: Word(64n), +wb: Word(64n), +bres: Bool,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}, +hs: {U32.is_lt(src, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  hcc: @+tail: Bs() -> {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(cc), Con{Sd.Byte.from_u32(195), tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.setcc{cond, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
  hcond: {XW.Cond.holds(cond, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == bres : Bool},
  eva: {XE.Regs.get(rs, dst) == wa : Word(64n)}, evb: {XE.Regs.get(rs, src) == wb : Word(64n)},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.setcc(cc, dst, Ob.X.rr64(57, dst, src, o)),
         Xe.pure.then(o => Ob.X.rr64(57, dst, src, o), o => Ob.X.setcc(cc, dst, o), Xe.pure.rr64(57, dst, src), Xe.pure.setcc(cc, dst))),
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BinStep(e, rs, xbytes, bits, rsp, rbp, dst,
    Xe.pure.bs(o => Ob.X.setcc(cc, dst, Ob.X.rr64(57, dst, src, o)),
      Xe.pure.then(o => Ob.X.rr64(57, dst, src, o), o => Ob.X.setcc(cc, dst, o), Xe.pure.rr64(57, dst, src), Xe.pure.setcc(cc, dst))),
    St.Val64(Ex.Wasm.bool(bres))):
  +bs1 = Xe.pure.bs(o => Ob.X.rr64(57, dst, src, o), Xe.pure.rr64(57, dst, src))
  +bs2 = Xe.pure.bs(o => Ob.X.setcc(cc, dst, o), Xe.pure.setcc(cc, dst))
  +bs_all = Xe.pure.bs(o => Ob.X.setcc(cc, dst, Ob.X.rr64(57, dst, src, o)),
    Xe.pure.then(o => Ob.X.rr64(57, dst, src, o), o => Ob.X.setcc(cc, dst, o), Xe.pure.rr64(57, dst, src), Xe.pure.setcc(cc, dst)))
  +ebs = Xe.pure.bs.then(o => Ob.X.rr64(57, dst, src, o), o => Ob.X.setcc(cc, dst, o), Xe.pure.rr64(57, dst, src), Xe.pure.setcc(cc, dst))
  +sp = code_span.app(bs_all, bs1, bs2, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc1 = p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), sp)
  +hc2_0 = p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), sp)
  +fl = XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set_flags(rs1_r, fl)
  +hst1 = step.alu64.f(e, rs, xbytes, bits, 57, XS.AluOp.cmp{}, dst, src, wa, fl, dec.op.cmp,
    (%Equal.sym(Word(64n), XE.Regs.get(rs, dst), wa, eva) : {XE.Alu.eval64(XS.AluOp.cmp{}, _, XE.Regs.get(rs, src)) == XE.AluRes{wa, fl, False{}} : XE.AluRes};
     %Equal.sym(Word(64n), XE.Regs.get(rs, src), wb, evb) : {XE.Alu.eval64(XS.AluOp.cmp{}, wa, _) == XE.AluRes{wa, fl, False{}} : XE.AluRes}; {==}),
    hd, hs, cs, hc1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set_flags(rs1_r, fl), Mc.regs.rip.set_rip(rs, rip1))
  +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_0)
  +hst2 = Mc.step.setcc(e, rs1, xbytes, bits, cc, cond, dst, hd, hcc, cs, hc2)
  +r11v = Mc.setcc.r11(XE.Regs.get(rs1, 11), XW.Cond.holds(cond, XE.Regs.flags(rs1)))
  +rs2_a = XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)))
  +rs2_b = XE.Regs.set(rs2_a, 11, r11v)
  +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(8n))
  +rs2_c = XE.Regs.set_rip(rs2_b, rip2)
  +rs2 = XE.Regs.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))))
  +efl1 = regs.flags.set_flags(rs1_r, fl)
  +hp1 = Iv.pinned.set_flags(rs1_r, rsp, rbp, fl, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp))
  +hp2 = Iv.pinned.set_reg_other(rs2_c, rsp, rbp, dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))),
    Iv.pinned.set_rip(rs2_b, rsp, rbp, rip2,
      pinned.set_scratch(rs2_a, rsp, rbp, 11, r11v, Iv.pinned.set_rip(rs1, rsp, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), hp1), Inr{{==}})),
    hd, hne4, hne5, hne12, hne13, hne14, hne15)
  +elen: {List.length(&2, Word(8n), bs_all) == 11n : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), 11n,
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs1, bs2), ebs), list.len.kapp(Word(8n), bs1, bs2))
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 11n, elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
       Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_c), rip2,
         St.regs.rip.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))), hd), Mc.regs.rip.set_rip(rs2_b, rip2)),
       Equal.trans(Word(64n), rip2, Word.add(64n, rip1, XW.U64.from_nat(8n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs1), rip1, erip1),
         Mc.add.rip.assoc(XE.Regs.rip(rs), 3n, 8n))))
  +hget: {XE.Regs.get(rs2, dst) == St.Val64(Ex.Wasm.bool(bres)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))), St.Val64(Ex.Wasm.bool(bres)),
      St.regs.get.set.eq(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))), hd),
      (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl, efl1) : {XE.Exec.setcc.byte(XW.Cond.holds(cond, _)) == St.Val64(Ex.Wasm.bool(bres)) : Word(64n)};
       %Equal.sym(Bool, XW.Cond.holds(cond, fl), bres, hcond) : {XE.Exec.setcc.byte(_) == St.Val64(Ex.Wasm.bool(bres)) : Word(64n)};
       setcc.val64(bres)))
  +hslots_c = slot_regs_eq.set_rip(rs, rs2_b, rip2,
    slot_regs_eq.set_reserved(rs, rs2_a, 11, r11v, {==}, {==},
      slot_regs_eq.set_rip(rs, rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)),
        slot_regs_eq.set_flags(rs, rs1_r, fl, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs))))))
  (3n, (rs2, (bits, ({==}, ({==}, (XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hst1, hst2),
    (erip2, (hp2, (hget, slot_regs_ex.of_set(rs, rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1))), hd, hslots_c))))))))))

def step.emit.cmp(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cc: U32, +cond: XW.Cond, +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +bres: Bool, +rest: List<&2, Sx.Wasm.Value>,
  hcc: @+tail: Bs() -> {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(cc), Con{Sd.Byte.from_u32(195), tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.setcc{cond, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
  +hcond: {XW.Cond.holds(cond, XW.Flags.sub(64n, wa, wb, Word.sub(64n, wa, wb))) == bres : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d)), Con{Ex.Wasm.bool(bres), rest}):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  step.bin2(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{wa}, Sx.Wasm.Value.i64{wb}, Ex.Wasm.bool(bres), rest,
    +dst => +src => o => Ob.X.setcc(cc, dst, Ob.X.rr64(57, dst, src, o)),
    +dst => +src => Xe.pure.bs(o => Ob.X.setcc(cc, dst, Ob.X.rr64(57, dst, src, o)),
      Xe.pure.then(o => Ob.X.rr64(57, dst, src, o), o => Ob.X.setcc(cc, dst, o), Xe.pure.rr64(57, dst, src), Xe.pure.setcc(cc, dst))),
    Xe.pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o), Xe.pure.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.setcc(cc, Ob.Slot.reg(a))),
    Xe.pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), 11, o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o), Xe.pure.rr64(57, Ob.Slot.reg(a), 11), Xe.pure.setcc(cc, Ob.Slot.reg(a))),
    Xe.pure.then(o => Ob.X.rr64(57, 3, 11, o), o => Ob.X.setcc(cc, 3, o), Xe.pure.rr64(57, 3, 11), Xe.pure.setcc(cc, 3)),
    {==}, {==}, {==},
    Xe.pure.bs(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d)),
    pure.bs.uniq(o => Ob.Emit.cmp(cc, ctx, d, o), Xe.pure.cmp(cc, ctx, d),
      pure.bin2(o => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o)),
        o => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), 11, o)),
        o => Ob.X.setcc(cc, 3, Ob.X.rr64(57, 3, 11, o)),
        Xe.pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o), Xe.pure.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b)), Xe.pure.setcc(cc, Ob.Slot.reg(a))),
        Xe.pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), 11, o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o), Xe.pure.rr64(57, Ob.Slot.reg(a), 11), Xe.pure.setcc(cc, Ob.Slot.reg(a))),
        Xe.pure.then(o => Ob.X.rr64(57, 3, 11, o), o => Ob.X.setcc(cc, 3, o), Xe.pure.rr64(57, 3, 11), Xe.pure.setcc(cc, 3)), ctx, d)),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +src => +hd => +hs => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => _ => eva => evb => +hp0 => hc0 =>
      binstep.cmp(e, rs0, xbytes, bits0, cc, cond, rsp, rbp, dst, src, wa, wb, bres, hd, hs, hne4, hne5, hne12, hne13, hne14, hne15, hcc, hcond, eva, evb, hp0, cs, hc0))



# 4.5 Section 4C-1: Shift opcodes (shl, shr, shl32, shr32)
# --------------------------------------------------------

def list.len0.nil(-A: Data, xs: List<&2, A>, h: {List.length(&2, A, xs) == 0n : Nat}) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+hd, +tl}: K.ff({Con{hd, tl} == Nil{} : List<&2, A>}, (%Equal.sym(Nat, 1n+List.length(&2, A, tl), 0n, h) : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))

def nat.add2.eq2(n: Nat, h: {2n+n == 2n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+m: K.ff({1n+m == 0n : Nat}, (%Equal.sym(Nat, 3n+m, 2n, h) : {Nat.is_eq(_, 2n) == True{} : Bool}; {==}))

def u32.eq2.len0(+d: U32, +n: Nat, +hd: {U32.to_nat(d) == 2n+n : Nat}, +heq: {U32.is_eq(d, 2) == True{} : Bool}) -> {n == 0n : Nat}:
  +ed2: {d == 2 : U32} = Q.eq.of(d, 2, heq)
  nat.add2.eq2(n, Equal.trans(Nat, 2n+n, U32.to_nat(d), 2n, Equal.sym(Nat, U32.to_nat(d), 2n+n, hd),
    Equal.cong(U32, Nat, z => U32.to_nat(z), d, 2, ed2)))

def slot_regs_ex.trans_same(+rs0: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +dst: U32,
  +h01: SlotRegsEx(rs0, rs1, dst), +h12: SlotRegsEx(rs1, rs2, 3)) -> SlotRegsEx(rs0, rs2, dst):
  (slot_eq_at.of.if(U32.is_eq(0, dst), rs0, rs2, dst, 0, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), XE.Regs.get(rs0, 0),
       slot_regs_ex.get(rs1, rs2, 3, 0, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 0, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(1, dst), rs0, rs2, dst, 1, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1),
       slot_regs_ex.get(rs1, rs2, 3, 1, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 1, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(2, dst), rs0, rs2, dst, 2, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), XE.Regs.get(rs0, 2),
       slot_regs_ex.get(rs1, rs2, 3, 2, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 2, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(6, dst), rs0, rs2, dst, 3, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6),
       slot_regs_ex.get(rs1, rs2, 3, 3, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 3, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(7, dst), rs0, rs2, dst, 4, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7),
       slot_regs_ex.get(rs1, rs2, 3, 4, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 4, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(8, dst), rs0, rs2, dst, 5, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8),
       slot_regs_ex.get(rs1, rs2, 3, 5, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 5, {==}, hne, h01))),
  (slot_eq_at.of.if(U32.is_eq(9, dst), rs0, rs2, dst, 6, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9),
       slot_regs_ex.get(rs1, rs2, 3, 6, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 6, {==}, hne, h01))),
   slot_eq_at.of.if(U32.is_eq(10, dst), rs0, rs2, dst, 7, {==}, hne =>
     Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10),
       slot_regs_ex.get(rs1, rs2, 3, 7, {==}, {==}, h12), slot_regs_ex.get(rs0, rs1, dst, 7, {==}, hne, h01))))))))))

def slot_regs_eq.restore1(+rs0: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs,
  h01: SlotRegsEx(rs0, rs1, 1), h12: SlotRegsEx(rs1, rs2, 1),
  he1: {XE.Regs.get(rs2, 1) == XE.Regs.get(rs0, 1) : Word(64n)}) -> SlotRegsEx(rs0, rs2, 3):
  (a0, (_, (a2, (a3, (a4, (a5, (a6, a7))))))) = h01
  (b0, (_, (b2, (b3, (b4, (b5, (b6, b7))))))) = h12
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), XE.Regs.get(rs0, 0), b0, a0),
  (he1,
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), XE.Regs.get(rs0, 2), b2, a2),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), b3, a3),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), b4, a4),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), b5, a5),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), b6, a6),
   Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), b7, a7))))))))

# Shift 1-step result (also preserves r11!)
def ShiftStep(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +vres: Word(64n)) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2(XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2({XE.Regs.get(rs2, dst) == vres : Word(64n)},
    K.P2({XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)},
         SlotRegsEx(rs, rs2, dst))))))>>

def use_shift(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -rsp: Word(64n), -rbp: Word(64n), -dst: U32, -bs: Bs(), -vres: Word(64n), -R: Data,
  res: ShiftStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres),
  f: @+rs2: XE.Regs -> @+bits2: List<&2, Bool> -> (
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> {XE.Regs.get(rs2, dst) == vres : Word(64n)} ->
    {XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)} ->
    SlotRegsEx(rs, rs2, dst) -> R)) -> R:
  (+rs2, (+bits2, (hst, (herip, (hp2, (hres, (hr11, hother))))))) = res
  f(rs2, bits2, hst, herip, hp2, hres, hr11, hother)

def shift_step.of(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +len: Nat, +val: Word(64n), +vres: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  hne11: {U32.is_eq(dst, 11) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +elen: {List.length(&2, Word(8n), bs) == len : Nat},
  +eval: {val == vres : Word(64n)},
  +res: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), fl), dst, val), xbytes, bits2))>>) ->
  ShiftStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres):
  (+fl, (+bits2, +hst)) = res
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rsf = XE.Regs.set_flags(rs1, fl)
  +rs2 = XE.Regs.set(rsf, dst, val)
  +erip: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs), len, elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rsf), rip1,
       St.regs.rip.set(rsf, dst, val, hd),
       Equal.trans(Word(64n), XE.Regs.rip(rsf), XE.Regs.rip(rs1), rip1, St.regs.rip.set_flags(rs1, fl), Mc.regs.rip.set_rip(rs, rip1))))
  +hp2 = Iv.pinned.set_reg_other(rsf, rsp, rbp, dst, val,
    Iv.pinned.set_flags(rs1, rsp, rbp, fl, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp)), hd, hne4, hne5, hne12, hne13, hne14, hne15)
  +hget: {XE.Regs.get(rs2, dst) == vres : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), val, vres, St.regs.get.set.eq(rsf, dst, val, hd), eval)
  +hr11: {XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rsf, 11), XE.Regs.get(rs, 11),
      St.regs.get.set.ne(rsf, dst, 11, val, hd, {==}, hne11),
      Equal.trans(Word(64n), XE.Regs.get(rsf, 11), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11),
        St.regs.get.set_flags(rs1, 11, fl), St.regs.get.set_rip(rs, 11, rip1)))
  (rs2, (bits2, (hst, (erip, (hp2, (hget, (hr11,
    slot_regs_ex.of_set(rs, rsf, dst, val, hd,
      slot_regs_eq.set_flags(rs, rs1, fl, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))))))))))

def pure.shift.t(+is64: Bool, +ext: U32, +ctx: Ob.Ctx, +d: U32, heq: {U32.is_eq(d, 2) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d)) ==
   Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, 0, o), Xe.pure.shift_sz(is64, ext, 0)) : Bs()}:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if.t(U32.is_eq(d, 2),
    o1 => Ob.X.shift.sz(is64, ext, Ob.R.rax(), o1),
    o1 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(),
      Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), o1)))))),
    Xe.pure.shift_sz(is64, ext, Ob.R.rax()),
    Xe.pure.then(o => Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), o),
      o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))))),
      Xe.pure.mov64(Ob.R.r11(), Ob.R.rcx()),
      Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), o)))),
        Xe.pure.load_slot(ctx, a, Ob.R.rbx()),
        Xe.pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rcx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), o))),
          Xe.pure.load_slot(ctx, b, Ob.R.rcx()),
          Xe.pure.then(o => Ob.X.shift.sz(is64, ext, Ob.R.rbx(), o),
            o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), o)),
            Xe.pure.shift_sz(is64, ext, Ob.R.rbx()),
            Xe.pure.then(o => Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
              Xe.pure.mov64(Ob.R.rcx(), Ob.R.r11()), Xe.pure.store_slot(ctx, a, Ob.R.rbx())))))),
    heq)

def pure.bs.then6_nested(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, -f3: Ob.Out -> Ob.Out,
  -f4: Ob.Out -> Ob.Out, -f5: Ob.Out -> Ob.Out, -f6: Ob.Out -> Ob.Out,
  p1: Xe.Pure(f1), p2: Xe.Pure(f2), p3: Xe.Pure(f3), p4: Xe.Pure(f4), p5: Xe.Pure(f5), p6: Xe.Pure(f6)) ->
  {Xe.pure.bs(o => f6(f5(f4(f3(f2(f1(o)))))),
     Xe.pure.then(f1, o => f6(f5(f4(f3(f2(o))))), p1,
       Xe.pure.then(f2, o => f6(f5(f4(f3(o)))), p2,
         Xe.pure.then(f3, o => f6(f5(f4(o))), p3,
           Xe.pure.then(f4, o => f6(f5(o)), p4,
             Xe.pure.then(f5, f6, p5, p6)))))) ==
   K.app(Word(8n), Xe.pure.bs(f1, p1),
   K.app(Word(8n), Xe.pure.bs(f2, p2),
   K.app(Word(8n), Xe.pure.bs(f3, p3),
   K.app(Word(8n), Xe.pure.bs(f4, p4),
   K.app(Word(8n), Xe.pure.bs(f5, p5),
                   Xe.pure.bs(f6, p6)))))) : Bs()}:
  (+bs1, _) = p1
  (+bs2, _) = p2
  (+bs3, _) = p3
  (+bs4, _) = p4
  (+bs5, _) = p5
  (+bs6, _) = p6
  {==}

def pure.shift.f(+is64: Bool, +ext: U32, +ctx: Ob.Ctx, +d: U32, hne: {U32.is_eq(d, 2) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(11, 1, o), Xe.pure.mov64(11, 1)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 3)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 1, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 1)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, 3, o), Xe.pure.shift_sz(is64, ext, 3)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(1, 11, o), Xe.pure.mov64(1, 11)),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 2), 3, o), Xe.pure.store_slot(ctx, U32.sub(d, 2), 3))))))) : Bs()}:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  -f1: Ob.Out -> Ob.Out = o => Ob.X.mov64(11, 1, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, a, 3, o)
  -f3: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, b, 1, o)
  -f4: Ob.Out -> Ob.Out = o => Ob.X.shift.sz(is64, ext, 3, o)
  -f5: Ob.Out -> Ob.Out = o => Ob.X.mov64(1, 11, o)
  -f6: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, a, 3, o)
  -f_all: Ob.Out -> Ob.Out = o => f6(f5(f4(f3(f2(f1(o))))))
  -p_all: Xe.Pure(f_all) =
    Xe.pure.then(f1, o => f6(f5(f4(f3(f2(o))))), Xe.pure.mov64(11, 1),
      Xe.pure.then(f2, o => f6(f5(f4(f3(o)))), Xe.pure.load_slot(ctx, a, 3),
        Xe.pure.then(f3, o => f6(f5(f4(o))), Xe.pure.load_slot(ctx, b, 1),
          Xe.pure.then(f4, o => f6(f5(o)), Xe.pure.shift_sz(is64, ext, 3),
            Xe.pure.then(f5, f6, Xe.pure.mov64(1, 11), Xe.pure.store_slot(ctx, a, 3))))))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d)),
    Xe.pure.bs(f_all, p_all),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.mov64(11, 1)),
    K.app(Word(8n), Xe.pure.bs(f2, Xe.pure.load_slot(ctx, a, 3)),
    K.app(Word(8n), Xe.pure.bs(f3, Xe.pure.load_slot(ctx, b, 1)),
    K.app(Word(8n), Xe.pure.bs(f4, Xe.pure.shift_sz(is64, ext, 3)),
    K.app(Word(8n), Xe.pure.bs(f5, Xe.pure.mov64(1, 11)),
                    Xe.pure.bs(f6, Xe.pure.store_slot(ctx, a, 3))))))),
    pure.if.f(U32.is_eq(d, 2), o1 => Ob.X.shift.sz(is64, ext, 0, o1), f_all, Xe.pure.shift_sz(is64, ext, 0), p_all, hne),
    pure.bs.then6_nested(f1, f2, f3, f4, f5, f6,
      Xe.pure.mov64(11, 1), Xe.pure.load_slot(ctx, a, 3), Xe.pure.load_slot(ctx, b, 1),
      Xe.pure.shift_sz(is64, ext, 3), Xe.pure.mov64(1, 11), Xe.pure.store_slot(ctx, a, 3)))

def step.emit.shift.go(eq2: Bool, +is64: Bool, +ext: U32, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +va: Sx.Wasm.Value, +vb: Sx.Wasm.Value, +vres: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +heq2: {U32.is_eq(d, 2) == eq2 : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{vb, Con{va, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  hcore: @+rs0: XE.Regs -> @+bits0: List<&2, Bool> -> @+dst: U32 ->
    ({U32.is_lt(dst, 16) == True{} : Bool} ->
     {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
     {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
     {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
     {U32.is_eq(dst, 11) == False{} : Bool} ->
     {XE.Regs.get(rs0, dst) == St.Val64(va) : Word(64n)} ->
     {XE.Regs.get(rs0, 1) == St.Val64(vb) : Word(64n)} ->
     Iv.PinnedRegs(rs0, rsp, rbp) ->
     Mc.CodeSpan(Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, dst, o), Xe.pure.shift_sz(is64, ext, dst)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) ->
     ShiftStep(e, rs0, xbytes, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, dst, o), Xe.pure.shift_sz(is64, ext, dst)), St.Val64(vres)))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d)), Con{vres, rest}):
  match eq2:
    case True{}:
      +hlen0 = u32.eq2.len0(d, List.length(&2, Sx.Wasm.Value, rest), hd_len, heq2)
      +ernil = list.len0.nil(Sx.Wasm.Value, rest, hlen0)
      +hstk_n: Iv.StackRel(rs, xbytes, rbp, ctx, Con{vb, Con{va, Nil{}}}) = (%ernil : Iv.StackRel(rs, xbytes, rbp, ctx, Con{vb, Con{va, _}}); hstk)
      +evb = p2.fst({XE.Regs.get(rs, 1) == St.Val64(vb) : Word(64n)}, K.P2({XE.Regs.get(rs, 0) == St.Val64(va) : Word(64n)}, Unit), hstk_n)
      +hstk_a = p2.snd({XE.Regs.get(rs, 1) == St.Val64(vb) : Word(64n)}, K.P2({XE.Regs.get(rs, 0) == St.Val64(va) : Word(64n)}, Unit), hstk_n)
      +eva = p2.fst({XE.Regs.get(rs, 0) == St.Val64(va) : Word(64n)}, Unit, hstk_a)
      +bs_all = Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d))
      +bs_t = Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, 0, o), Xe.pure.shift_sz(is64, ext, 0))
      +ebs = pure.shift.t(is64, ext, ctx, d, heq2)
      +hc1: Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      use_shift(e, rs, xbytes, bits, rsp, rbp, 0, bs_t, St.Val64(vres),
        OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        hcore(rs, bits, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, eva, evb, hp, hc1),
        +rs2 => +bits2 => hst => herip => hp2 => hres => _ => _ =>
          (1n, (rs2, (xbytes, (bits2, ({==}, ({==}, (hst,
            ((%Equal.sym(Bs(), bs_all, bs_t, ebs) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; herip),
             (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
               (%Equal.sym(List<&2, Sx.Wasm.Value>, rest, Nil{}, ernil) : Iv.StackRel(rs2, xbytes, rbp, ctx, Con{vres, _});
                (hres, Unit{})))))))))))))
    case False{}:
      (_, (+hhi, (+hle, _))) = hfs
      (+hvb_slot, +hstk_va) = hstk
      +hva_slot = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_va)
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_va)
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ef_b = p2.fst({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +hbd = p2.snd({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
        p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)
      +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +hab = p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
        p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
      +had = u32.lt_trans(a, b, d, hab, hbd)
      +bs_all = Xe.pure.bs(o => Ob.Emit.shift(is64, ext, ctx, d, o), Xe.pure.shift(is64, ext, ctx, d))
      +bs_m1 = Xe.pure.bs(o => Ob.X.mov64(11, 1, o), Xe.pure.mov64(11, 1))
      +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
      +bs_lb = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 1, o), Xe.pure.load_slot(ctx, b, 1))
      +bs_sh = Xe.pure.bs(o => Ob.X.shift.sz(is64, ext, 3, o), Xe.pure.shift_sz(is64, ext, 3))
      +bs_m2 = Xe.pure.bs(o => Ob.X.mov64(1, 11, o), Xe.pure.mov64(1, 11))
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
      +bs_56 = K.app(Word(8n), bs_m2, bs_st)
      +bs_46 = K.app(Word(8n), bs_sh, bs_56)
      +bs_36 = K.app(Word(8n), bs_lb, bs_46)
      +bs_26 = K.app(Word(8n), bs_la, bs_36)
      +ebs = pure.shift.f(is64, ext, ctx, d, heq2)
      +l_la = List.length(&2, Word(8n), bs_la)
      +l_lb = List.length(&2, Word(8n), bs_lb)
      +l_sh = List.length(&2, Word(8n), bs_sh)
      +l_st = List.length(&2, Word(8n), bs_st)
      +l_56 = List.length(&2, Word(8n), bs_56)
      +l_46 = List.length(&2, Word(8n), bs_46)
      +l_36 = List.length(&2, Word(8n), bs_36)
      +l_26 = List.length(&2, Word(8n), bs_26)
      +l_all = List.length(&2, Word(8n), bs_all)
      +el_56 = list.len.kapp(Word(8n), bs_m2, bs_st)
      +el_46 = list.len.kapp(Word(8n), bs_sh, bs_56)
      +el_36 = list.len.kapp(Word(8n), bs_lb, bs_46)
      +el_26 = list.len.kapp(Word(8n), bs_la, bs_36)
      +el_all: {l_all == Nat.add(3n, l_26) : Nat} =
        Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_m1, bs_26)), Nat.add(3n, l_26),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_m1, bs_26), ebs), list.len.kapp(Word(8n), bs_m1, bs_26))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
      +rip2 = Word.add(64n, rip1, XW.U64.from_nat(l_la))
      +rip3 = Word.add(64n, rip2, XW.U64.from_nat(l_lb))
      +rip4 = Word.add(64n, rip3, XW.U64.from_nat(l_sh))
      +rip5 = Word.add(64n, rip4, XW.U64.from_nat(3n))
      +sp1 = code_span.app(bs_all, bs_m1, bs_26, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_m1 = p2.fst(Mc.CodeSpan(bs_m1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)), Mc.CodeSpan(bs_26, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +hc_26 = p2.snd(Mc.CodeSpan(bs_m1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)), Mc.CodeSpan(bs_26, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +sp2 = Mc.code_span.split_k(bs_la, bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_26)
      +hc_la0 = p2.fst(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +hc_36 = p2.snd(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +sp3 = Mc.code_span.split_k(bs_lb, bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_36)
      +hc_lb0 = p2.fst(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp3)
      +hc_46 = p2.snd(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp3)
      +sp4 = Mc.code_span.split_k(bs_sh, bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hc_46)
      +hc_sh0 = p2.fst(Mc.CodeSpan(bs_sh, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
      +hc_56 = p2.snd(Mc.CodeSpan(bs_sh, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
      +sp5 = Mc.code_span.split_k(bs_m2, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_56)
      +hc_m20 = p2.fst(Mc.CodeSpan(bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
      +hc_st0 = p2.snd(Mc.CodeSpan(bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
      # Step 1: mov r11, rcx
      +hst1 = Mc.step.mov64(e, rs, xbytes, bits, 11, 1, {==}, {==}, cs, hc_m1)
      +rs_r1 = XE.Regs.set_rip(rs, rip1)
      +rs1 = XE.Regs.set(rs_r1, 11, XE.Regs.get(rs, 1))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs_r1), rip1, St.regs.rip.set(rs_r1, 11, XE.Regs.get(rs, 1), {==}), Mc.regs.rip.set_rip(rs, rip1))
      +hp1 = pinned.set_scratch(rs_r1, rsp, rbp, 11, XE.Regs.get(rs, 1), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Inr{{==}})
      +erbp1 = pinned.rbp(rs1, rsp, rbp, hp1)
      +hslots1 = slot_regs_eq.set_reserved(rs, rs_r1, 11, XE.Regs.get(rs, 1), {==}, {==}, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))
      +hr11_1: {XE.Regs.get(rs1, 11) == XE.Regs.get(rs, 1) : Word(64n)} = St.regs.get.set.eq(rs_r1, 11, XE.Regs.get(rs, 1), {==})
      +hstk1 = stack_rel.of_regs(rs, rs1, xbytes, rbp, ctx, Con{vb, Con{va, rest}}, hslots1, hstk)
      +hvb1 = p2.fst({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(vb) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, Con{va, rest}), hstk1)
      +hstk_va1 = p2.snd({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(vb) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, Con{va, rest}), hstk1)
      +hva1 = p2.fst({Iv.SlotVal(rs1, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(va) : Word(64n)},
        Iv.StackRel(rs1, xbytes, rbp, ctx, rest), hstk_va1)
      # Step 2: load_slot(a, rbx)
      +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(l_la))
      +erip2_raw = Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_la)), XE.Regs.rip(rs1), rip1, erip1)
      +rs_r2 = XE.Regs.set_rip(rs1, rip2_raw)
      +rs2 = XE.Regs.set(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a))
      +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs_r2), rip2, St.regs.rip.set(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}),
          Equal.trans(Word(64n), XE.Regs.rip(rs_r2), rip2_raw, rip2, Mc.regs.rip.set_rip(rs1, rip2_raw), erip2_raw))
      +hp2 = pinned.set_scratch(rs_r2, rsp, rbp, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), Iv.pinned.set_rip(rs1, rsp, rbp, rip2_raw, hp1), Inl{{==}})
      +erbp2 = pinned.rbp(rs2, rsp, rbp, hp2)
      +hslots2 = slot_regs_eq.set_reserved(rs, rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}, {==}, slot_regs_eq.set_rip(rs, rs1, rip2_raw, hslots1))
      +hr11_2: {XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 1) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs_r2, 11), XE.Regs.get(rs, 1),
          St.regs.get.set.ne(rs_r2, 3, 11, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs_r2, 11), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 1), St.regs.get.set_rip(rs1, 11, rip2_raw), hr11_1))
      +eva2: {XE.Regs.get(rs2, 3) == St.Val64(va) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 3), Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), St.Val64(va),
          St.regs.get.set.eq(rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {Iv.SlotVal(rs1, xbytes, _, ctx, a) == St.Val64(va) : Word(64n)};
           %ef_a : {Iv.SlotVal(rs1, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva1))
      +hvb2: {Iv.SlotVal(rs2, xbytes, rbp, ctx, b) == St.Val64(vb) : Word(64n)} =
        Equal.trans(Word(64n), Iv.SlotVal(rs2, xbytes, rbp, ctx, b), Iv.SlotVal(rs1, xbytes, rbp, ctx, b), St.Val64(vb),
          slot_val.of_regs.if(U32.is_lt(b, 8), rs1, rs2, xbytes, rbp, ctx, b, {==},
            slot_regs_eq.set_reserved(rs1, rs_r2, 3, Iv.SlotVal(rs1, xbytes, XE.Regs.get(rs1, 5), ctx, a), {==}, {==}, slot_regs_eq.set_rip(rs1, rs1, rip2_raw, slot_regs_eq.refl(rs1)))),
          (%ef_b : {Iv.SlotVal(rs1, xbytes, rbp, ctx, _) == St.Val64(vb) : Word(64n)}; hvb1))
      # Step 3: load_slot(b, rcx)
      +rip3_raw = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_lb))
      +erip3_raw = Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_lb)), XE.Regs.rip(rs2), rip2, erip2)
      +rs_r3 = XE.Regs.set_rip(rs2, rip3_raw)
      +rs3 = XE.Regs.set(rs_r3, 1, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b))
      +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs_r3), rip3, St.regs.rip.set(rs_r3, 1, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), {==}),
          Equal.trans(Word(64n), XE.Regs.rip(rs_r3), rip3_raw, rip3, Mc.regs.rip.set_rip(rs2, rip3_raw), erip3_raw))
      +hp3 = Iv.pinned.set_reg_other(rs_r3, rsp, rbp, 1, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b),
        Iv.pinned.set_rip(rs2, rsp, rbp, rip3_raw, hp2), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hslots3 = slot_regs_ex.of_set(rs, rs_r3, 1, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), {==}, slot_regs_eq.set_rip(rs, rs2, rip3_raw, hslots2))
      +hr11_3: {XE.Regs.get(rs3, 11) == XE.Regs.get(rs, 1) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs_r3, 11), XE.Regs.get(rs, 1),
          St.regs.get.set.ne(rs_r3, 1, 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs_r3, 11), XE.Regs.get(rs2, 11), XE.Regs.get(rs, 1), St.regs.get.set_rip(rs2, 11, rip3_raw), hr11_2))
      +eva3: {XE.Regs.get(rs3, 3) == St.Val64(va) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 3), XE.Regs.get(rs_r3, 3), St.Val64(va),
          St.regs.get.set.ne(rs_r3, 1, 3, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs_r3, 3), XE.Regs.get(rs2, 3), St.Val64(va), St.regs.get.set_rip(rs2, 3, rip3_raw), eva2))
      +evb3: {XE.Regs.get(rs3, 1) == St.Val64(vb) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 1), Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), St.Val64(vb),
          St.regs.get.set.eq(rs_r3, 1, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {Iv.SlotVal(rs2, xbytes, _, ctx, b) == St.Val64(vb) : Word(64n)}; hvb2))
      use_load(e, rs1, xbytes, bits, ctx, a, 3, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        step.load_slot(e, rs1, xbytes, bits, ctx, a, 3, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_la0)),
        +k2 => hk2 => hst2 =>
          use_load(e, rs2, xbytes, bits, ctx, b, 1, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
            step.load_slot(e, rs2, xbytes, bits, ctx, b, 1, {==}, {==}, {==},
              (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
              (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
              cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lb0)),
            +k3 => hk3 => hst3 =>
              use_shift(e, rs3, xbytes, bits, rsp, rbp, 3, bs_sh, St.Val64(vres),
                OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
                hcore(rs3, bits, 3, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, eva3, evb3, hp3,
                  (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(bs_sh, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_sh0)),
                +rs4 => +bits4 => hst4 => +herip4_raw => hp4 => hres4 => hr11_4 => +hslots4_3 =>
                  +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(l_sh)), rip4,
                      herip4_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_sh)), XE.Regs.rip(rs3), rip3, erip3))
                  +hst5 = Mc.step.mov64(e, rs4, xbytes, bits4, 1, 11, {==}, {==}, cs,
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_m20))
                  +rip5_raw = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(3n))
                  +erip5_raw = Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs4), rip4, erip4)
                  +rs_r5 = XE.Regs.set_rip(rs4, rip5_raw)
                  +rs5 = XE.Regs.set(rs_r5, 1, XE.Regs.get(rs4, 11))
                  +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(rs_r5), rip5, St.regs.rip.set(rs_r5, 1, XE.Regs.get(rs4, 11), {==}),
                      Equal.trans(Word(64n), XE.Regs.rip(rs_r5), rip5_raw, rip5, Mc.regs.rip.set_rip(rs4, rip5_raw), erip5_raw))
                  +hp5 = Iv.pinned.set_reg_other(rs_r5, rsp, rbp, 1, XE.Regs.get(rs4, 11), Iv.pinned.set_rip(rs4, rsp, rbp, rip5_raw, hp4),
                    {==}, {==}, {==}, {==}, {==}, {==}, {==})
                  +hres5: {XE.Regs.get(rs5, 3) == St.Val64(vres) : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.get(rs5, 3), XE.Regs.get(rs_r5, 3), St.Val64(vres),
                      St.regs.get.set.ne(rs_r5, 1, 3, XE.Regs.get(rs4, 11), {==}, {==}, {==}),
                      Equal.trans(Word(64n), XE.Regs.get(rs_r5, 3), XE.Regs.get(rs4, 3), St.Val64(vres), St.regs.get.set_rip(rs4, 3, rip5_raw), hres4))
                  +he1_5: {XE.Regs.get(rs5, 1) == XE.Regs.get(rs, 1) : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.get(rs5, 1), XE.Regs.get(rs4, 11), XE.Regs.get(rs, 1),
                      St.regs.get.set.eq(rs_r5, 1, XE.Regs.get(rs4, 11), {==}),
                      Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(rs3, 11), XE.Regs.get(rs, 1), hr11_4, hr11_3))
                  +hslots5 = slot_regs_eq.restore1(rs, rs4, rs5,
                    slot_regs_ex.trans_same(rs, rs3, rs4, 1, hslots3, hslots4_3),
                    slot_regs_ex.of_set(rs4, rs_r5, 1, XE.Regs.get(rs4, 11), {==}, slot_regs_eq.set_rip(rs4, rs4, rip5_raw, slot_regs_eq.refl(rs4))),
                    he1_5)
                  use_store(e, rs5, xbytes, bits4, ctx, a, 3, rsp, rbp, rest, vres,
                    OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
                    step.store_slot(e, rs5, xbytes, bits4, ctx, a, 3, rsp, rbp, rest, vres, {==}, ef_a,
                      (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
                      hres5, hfs, spills_fit.slot(ctx, d, a, had, hsf), hp5,
                      stack_rel.of_regs(rs, rs5, xbytes, rbp, ctx, rest, hslots5, hrest),
                      cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_st0)),
                    +k6 => +rs6 => +xb6 => hk6 => hst6 => herip6_raw => hp6 => hbel6 => hstk6 =>
                      +k_tot = Nat.add(1n, Nat.add(k2, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6)))))
                      (k_tot, (rs6, (xb6, (bits4,
                        (nat.ge1.add_l(1n, Nat.add(k2, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6)))), {==}),
                         (K.le.trans(k_tot, 9n, 24n,
                            nat.le.add(1n, 1n, Nat.add(k2, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6)))), 8n, {==},
                              nat.le.add(k2, 2n, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6))), 6n, hk2,
                                nat.le.add(k3, 2n, Nat.add(1n, Nat.add(1n, k6)), 4n, hk3,
                                  nat.le.add(1n, 1n, Nat.add(1n, k6), 3n, {==}, nat.le.add(1n, 1n, k6, 2n, {==}, hk6))))), {==}),
                          (XSt.steps.trans(1n, Nat.add(k2, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6)))), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs6, xb6, bits4), hst1,
                             XSt.steps.trans(k2, Nat.add(k3, Nat.add(1n, Nat.add(1n, k6))), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs6, xb6, bits4), hst2,
                               XSt.steps.trans(k3, Nat.add(1n, Nat.add(1n, k6)), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs6, xb6, bits4), hst3,
                                 XSt.steps.trans(1n, Nat.add(1n, k6), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits4), Mc.StateOf(e, rs6, xb6, bits4), hst4,
                                   XSt.steps.trans(1n, k6, Mc.StateOf(e, rs4, xbytes, bits4), Mc.StateOf(e, rs5, xbytes, bits4), Mc.StateOf(e, rs6, xb6, bits4), hst5, hst6))))),
                           (Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, rip5, XW.U64.from_nat(l_st)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                              Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(l_st)), Word.add(64n, rip5, XW.U64.from_nat(l_st)),
                                herip6_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_st)), XE.Regs.rip(rs5), rip5, erip5)),
                              Equal.trans(Word(64n), Word.add(64n, rip5, XW.U64.from_nat(l_st)), Word.add(64n, rip4, XW.U64.from_nat(l_56)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                (%Equal.sym(Nat, l_56, Nat.add(3n, l_st), el_56) : {Word.add(64n, rip5, XW.U64.from_nat(l_st)) == Word.add(64n, rip4, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip4, 3n, l_st)),
                                Equal.trans(Word(64n), Word.add(64n, rip4, XW.U64.from_nat(l_56)), Word.add(64n, rip3, XW.U64.from_nat(l_46)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                  (%Equal.sym(Nat, l_46, Nat.add(l_sh, l_56), el_46) : {Word.add(64n, rip4, XW.U64.from_nat(l_56)) == Word.add(64n, rip3, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip3, l_sh, l_56)),
                                  Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(l_46)), Word.add(64n, rip2, XW.U64.from_nat(l_36)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                    (%Equal.sym(Nat, l_36, Nat.add(l_lb, l_46), el_36) : {Word.add(64n, rip3, XW.U64.from_nat(l_46)) == Word.add(64n, rip2, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip2, l_lb, l_46)),
                                    Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(l_36)), Word.add(64n, rip1, XW.U64.from_nat(l_26)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
                                      (%Equal.sym(Nat, l_26, Nat.add(l_la, l_36), el_26) : {Word.add(64n, rip2, XW.U64.from_nat(l_36)) == Word.add(64n, rip1, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip1, l_la, l_36)),
                                      (%Equal.sym(Nat, l_all, Nat.add(3n, l_26), el_all) : {Word.add(64n, rip1, XW.U64.from_nat(l_26)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(XE.Regs.rip(rs), 3n, l_26))))))),
                            (hp6, (hbel6, hstk6))))))))))))))

def step.emit.shift64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +wres: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hev: {XE.Exec.shift.eval(XS.Width.w64{}, sop, wa, wb) == wres : Word(64n)},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.shift(True{}, ext, ctx, d, o), Xe.pure.shift(True{}, ext, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.shift(True{}, ext, ctx, d, o), Xe.pure.shift(True{}, ext, ctx, d)), Con{Sx.Wasm.Value.i64{wres}, rest}):
  step.emit.shift.go(U32.is_eq(d, 2), True{}, ext, e, rs, xbytes, bits, ctx, d, rsp, rbp,
    Sx.Wasm.Value.i64{wa}, Sx.Wasm.Value.i64{wb}, Sx.Wasm.Value.i64{wres}, rest,
    {==}, hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => hne11 => eva => evb => +hp0 => hc0 =>
      shift_step.of(e, rs0, xbytes, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.shift64(ext, dst, o), Xe.pure.shift64(ext, dst)), 3n,
        XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs0, dst), XE.Regs.get(rs0, 1)), wres,
        hd, hne4, hne5, hne12, hne13, hne14, hne15, hne11, hp0, {==},
        (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), wa, eva) : {XE.Exec.shift.eval(XS.Width.w64{}, sop, _, XE.Regs.get(rs0, 1)) == wres : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs0, 1), wb, evb) : {XE.Exec.shift.eval(XS.Width.w64{}, sop, wa, _) == wres : Word(64n)}; hev),
        Mc.step.shift64(e, rs0, xbytes, bits0, ext, sop, he, e0, e1, e2, ee, dst, hd, cs, hc0)))

def step.emit.shift32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +xa: Word(32n), +xb: Word(32n), +xres: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hev: {XE.Exec.shift.eval(XS.Width.w32{}, sop, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xb)) == Sd.Word.pad(32n, 32n, xres) : Word(64n)},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xb}}, Con{Sx.Wasm.Value.i32{U32{xa}}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.shift(False{}, ext, ctx, d, o), Xe.pure.shift(False{}, ext, ctx, d)), Con{Sx.Wasm.Value.i32{U32{xres}}, rest}):
  step.emit.shift.go(U32.is_eq(d, 2), False{}, ext, e, rs, xbytes, bits, ctx, d, rsp, rbp,
    Sx.Wasm.Value.i32{U32{xa}}, Sx.Wasm.Value.i32{U32{xb}}, Sx.Wasm.Value.i32{U32{xres}}, rest,
    {==}, hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +bits0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => hne11 => eva => evb => +hp0 => hc0 =>
      shift_step.of(e, rs0, xbytes, bits0, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst)),
        Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n),
        XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs0, dst)), XE.Regs.get(rs0, 1))),
        Sd.Word.pad(32n, 32n, xres),
        hd, hne4, hne5, hne12, hne13, hne14, hne15, hne11, hp0, len.shift32(ext, dst),
        (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), Sd.Word.pad(32n, 32n, xa), eva) :
           {XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(_), XE.Regs.get(rs0, 1))) == Sd.Word.pad(32n, 32n, xres) : Word(64n)};
         %Equal.sym(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, xa)), Sd.Word.pad(32n, 32n, xa), zext32.pad32(xa)) :
           {XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, _, XE.Regs.get(rs0, 1))) == Sd.Word.pad(32n, 32n, xres) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs0, 1), Sd.Word.pad(32n, 32n, xb), evb) :
           {XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, Sd.Word.pad(32n, 32n, xa), _)) == Sd.Word.pad(32n, 32n, xres) : Word(64n)};
         Equal.trans(Word(64n), XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xb))),
           XW.U64.zext32(Sd.Word.pad(32n, 32n, xres)), Sd.Word.pad(32n, 32n, xres),
           Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Exec.shift.eval(XS.Width.w32{}, sop, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xb)), Sd.Word.pad(32n, 32n, xres), hev),
           zext32.pad32(xres))),
        Mc.step.shift32(e, rs0, xbytes, bits0, ext, sop, he, e0, e1, e2, ee, dst, hd, cs, hc0)))

# 4.6 Section 4C-2: Division and remainder opcodes (div, rem)
# -----------------------------------------------------------

def word.and.self(n: Nat, w: Word(n)) -> {Word.and(n, w, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, False{}, Word.and(p, t, t), t, word.and.self(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, True{}, Word.and(p, t, t), t, word.and.self(p, t))

def dec.op.test(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(133)), bs) ==
   XD.Decode.alu_rm_r(pre, XS.AluOp.test{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.op.xor(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(49)), bs) ==
   XD.Decode.alu_rm_r(pre, XS.AluOp.xor{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def pure.bs.then3_nested(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, -f3: Ob.Out -> Ob.Out,
  p1: Xe.Pure(f1), p2: Xe.Pure(f2), p3: Xe.Pure(f3)) ->
  {Xe.pure.bs(o => f3(f2(f1(o))), Xe.pure.then(f1, o => f3(f2(o)), p1, Xe.pure.then(f2, f3, p2, p3))) ==
   K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), Xe.pure.bs(f2, p2), Xe.pure.bs(f3, p3))) : Bs()}:
  (+bs1, _) = p1
  (+bs2, _) = p2
  (+bs3, _) = p3
  {==}

def pure.bs.then4_nested(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, -f3: Ob.Out -> Ob.Out, -f4: Ob.Out -> Ob.Out,
  p1: Xe.Pure(f1), p2: Xe.Pure(f2), p3: Xe.Pure(f3), p4: Xe.Pure(f4)) ->
  {Xe.pure.bs(o => f4(f3(f2(f1(o)))),
     Xe.pure.then(f1, o => f4(f3(f2(o))), p1,
       Xe.pure.then(f2, o => f4(f3(o)), p2, Xe.pure.then(f3, f4, p3, p4)))) ==
   K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), Xe.pure.bs(f2, p2), K.app(Word(8n), Xe.pure.bs(f3, p3), Xe.pure.bs(f4, p4)))) : Bs()}:
  (+bs1, _) = p1
  (+bs2, _) = p2
  (+bs3, _) = p3
  (+bs4, _) = p4
  {==}

def use_div64(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -q: Word(64n), -rem: Word(64n), -R: Data,
  res: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 0, q), 2, rem), fl), xbytes, bits2))>>,
  f: @+fl: XW.Flags -> @+bits2: List<&2, Bool> ->
    (XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 0, q), 2, rem), fl), xbytes, bits2)) -> R)) -> R:
  (+fl, (+bits2, hst)) = res
  f(fl, bits2, hst)

def SlotRegsEx02(+rs0: XE.Regs, +rs1: XE.Regs) -> Data:
  K.P2({XE.Regs.get(rs1, 1) == XE.Regs.get(rs0, 1) : Word(64n)},
  K.P2({XE.Regs.get(rs1, 6) == XE.Regs.get(rs0, 6) : Word(64n)},
  K.P2({XE.Regs.get(rs1, 7) == XE.Regs.get(rs0, 7) : Word(64n)},
  K.P2({XE.Regs.get(rs1, 8) == XE.Regs.get(rs0, 8) : Word(64n)},
  K.P2({XE.Regs.get(rs1, 9) == XE.Regs.get(rs0, 9) : Word(64n)},
       {XE.Regs.get(rs1, 10) == XE.Regs.get(rs0, 10) : Word(64n)})))))

def slot_regs_ex02.of_eq(+rs0: XE.Regs, +rs1: XE.Regs, h: SlotRegsEx(rs0, rs1, 3)) -> SlotRegsEx02(rs0, rs1):
  (_, (e1, (_, (e6, (e7, (e8, (e9, e10))))))) = h
  (e1, (e6, (e7, (e8, (e9, e10)))))

def slot_regs_ex02.set_rip(+rs0: XE.Regs, +rs1: XE.Regs, +rip: Word(64n), h: SlotRegsEx02(rs0, rs1)) ->
  SlotRegsEx02(rs0, XE.Regs.set_rip(rs1, rip)):
  (e1, (e6, (e7, (e8, (e9, e10))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1), St.regs.get.set_rip(rs1, 1, rip), e1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), St.regs.get.set_rip(rs1, 6, rip), e6),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), St.regs.get.set_rip(rs1, 7, rip), e7),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), St.regs.get.set_rip(rs1, 8, rip), e8),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), St.regs.get.set_rip(rs1, 9, rip), e9),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, rip), 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), St.regs.get.set_rip(rs1, 10, rip), e10))))))

def slot_regs_ex02.set_flags(+rs0: XE.Regs, +rs1: XE.Regs, +fl: XW.Flags, h: SlotRegsEx02(rs0, rs1)) ->
  SlotRegsEx02(rs0, XE.Regs.set_flags(rs1, fl)):
  (e1, (e6, (e7, (e8, (e9, e10))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1), St.regs.get.set_flags(rs1, 1, fl), e1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), St.regs.get.set_flags(rs1, 6, fl), e6),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), St.regs.get.set_flags(rs1, 7, fl), e7),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), St.regs.get.set_flags(rs1, 8, fl), e8),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), St.regs.get.set_flags(rs1, 9, fl), e9),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs1, fl), 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), St.regs.get.set_flags(rs1, 10, fl), e10))))))

def slot_regs_ex02.set_other(+rs0: XE.Regs, +rs1: XE.Regs, +r: U32, +v: Word(64n),
  +hr: {U32.is_lt(r, 16) == True{} : Bool},
  hn1: {U32.is_eq(r, 1) == False{} : Bool}, hn6: {U32.is_eq(r, 6) == False{} : Bool},
  hn7: {U32.is_eq(r, 7) == False{} : Bool}, hn8: {U32.is_eq(r, 8) == False{} : Bool},
  hn9: {U32.is_eq(r, 9) == False{} : Bool}, hn10: {U32.is_eq(r, 10) == False{} : Bool},
  h: SlotRegsEx02(rs0, rs1)) -> SlotRegsEx02(rs0, XE.Regs.set(rs1, r, v)):
  (e1, (e6, (e7, (e8, (e9, e10))))) = h
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1), St.regs.get.set.ne(rs1, r, 1, v, hr, {==}, hn1), e1),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), St.regs.get.set.ne(rs1, r, 6, v, hr, {==}, hn6), e6),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), St.regs.get.set.ne(rs1, r, 7, v, hr, {==}, hn7), e7),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), St.regs.get.set.ne(rs1, r, 8, v, hr, {==}, hn8), e8),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), St.regs.get.set.ne(rs1, r, 9, v, hr, {==}, hn9), e9),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1, r, v), 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), St.regs.get.set.ne(rs1, r, 10, v, hr, {==}, hn10), e10))))))

def slot_regs_eq.restore02(+rs0: XE.Regs, +rs1: XE.Regs, h: SlotRegsEx02(rs0, rs1),
  e0: {XE.Regs.get(rs1, 0) == XE.Regs.get(rs0, 0) : Word(64n)},
  e2: {XE.Regs.get(rs1, 2) == XE.Regs.get(rs0, 2) : Word(64n)}) -> SlotRegsEx(rs0, rs1, 3):
  (e1, (e6, (e7, (e8, (e9, e10))))) = h
  (e0, (e1, (e2, (e6, (e7, (e8, (e9, e10)))))))

def pinned.set_rsp(+rs: XE.Regs, +rsp0: Word(64n), +rsp1: Word(64n), +rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp0, rbp)) ->
  Iv.PinnedRegs(XE.Regs.set(rs, 4, rsp1), rsp1, rbp):
  (_, (e5, (e12, (e13, (e14, e15))))) = hp
  (St.regs.get.set.eq(rs, 4, rsp1, {==}),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, rsp1), 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set.ne(rs, 4, 5, rsp1, {==}, {==}, {==}), e5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, rsp1), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set.ne(rs, 4, 12, rsp1, {==}, {==}, {==}), e12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, rsp1), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set.ne(rs, 4, 13, rsp1, {==}, {==}, {==}), e13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, rsp1), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set.ne(rs, 4, 14, rsp1, {==}, {==}, {==}), e14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, rsp1), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set.ne(rs, 4, 15, rsp1, {==}, {==}, {==}), e15))))))

def pinned.set_flags(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +fl: XW.Flags, hp: Iv.PinnedRegs(rs, rsp, rbp)) ->
  Iv.PinnedRegs(XE.Regs.set_flags(rs, fl), rsp, rbp):
  (e4, (e5, (e12, (e13, (e14, e15))))) = hp
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 4), XE.Regs.get(rs, 4), rsp, St.regs.get.set_flags(rs, 4, fl), e4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set_flags(rs, 5, fl), e5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set_flags(rs, 12, fl), e12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set_flags(rs, 13, fl), e13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_flags(rs, 14, fl), e14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_flags(rs, 15, fl), e15))))))

def u64.le.refl(+a: Word(64n)) -> {XW.U64.le_u(a, a) == True{} : Bool}:
  %Equal.sym(Bool, XW.U64.le_u(a, a), Nat.is_le(Word.to_nat(64n, a), Word.to_nat(64n, a)), X.u64.le.nat(a, a)) : { _ == True{} : Bool}
  K.le.refl(Word.to_nat(64n, a))

def u64.lt.to_le(+a: Word(64n), +b: Word(64n), h: {XW.U64.lt_u(a, b) == True{} : Bool}) -> {XW.U64.le_u(a, b) == True{} : Bool}:
  %Equal.sym(Bool, XW.U64.le_u(a, b), Nat.is_le(Word.to_nat(64n, a), Word.to_nat(64n, b)), X.u64.le.nat(a, b)) : { _ == True{} : Bool}
  K.lt.weak(Word.to_nat(64n, a), Word.to_nat(64n, b),
    (%X.u64.lt.nat(a, b) : {_ == True{} : Bool}; h))

def sub16.lt_sub8(+a: Word(64n), +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool}) ->
  {XW.U64.lt_u(Word.sub(64n, a, H.W64(0, 16)), Word.sub(64n, a, H.W64(0, 8))) == True{} : Bool}:
  +h16_le: {XW.U64.le_u(H.W64(0, 16), a) == True{} : Bool} =
    XMm.u64.le.of_hi_lt(H.W64(0, 16), a,
      (%Equal.sym(U32, St.Hi(H.W64(0, 16)), 0, H.hi.of(0, 16)) : {U32.is_lt(_, St.Hi(a)) == True{} : Bool};
       Q.lt.le.trans(0, 28673, St.Hi(a), {==}, u32.ge.to_le(St.Hi(a), 28673, hhi))))
  word.sub.lt_r(64n, a, H.W64(0, 8), H.W64(0, 16), {==}, h16_le)

def pure.div.t(+is_rem: Bool, +ctx: Ob.Ctx, +d: U32, heq: {U32.is_eq(d, 2) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)) ==
   Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)) : Bs()}:
  pure.if.t(U32.is_eq(d, 2),
    o1 => Ob.Emit.div.fast(is_rem, o1),
    o1 => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o1),
    Xe.pure.div.fast(is_rem), Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1)), heq)

def pure.div.f(+is_rem: Bool, +ctx: Ob.Ctx, +d: U32, hne: {U32.is_eq(d, 2) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)) ==
   Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o),
              Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))) : Bs()}:
  pure.if.f(U32.is_eq(d, 2),
    o1 => Ob.Emit.div.fast(is_rem, o1),
    o1 => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o1),
    Xe.pure.div.fast(is_rem), Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1)), hne)

def pure.div.fast.bs(is_rem: Bool) ->
  {Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(133, 1, 1, o), Xe.pure.rr64(133, 1, 1)),
   K.app(Word(8n), [Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)],
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2()),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.div64(1, o), Xe.pure.div64(1)),
                   Bool.pick(Bs(), is_rem, Xe.pure.bs(o => Ob.X.mov64(0, 2, o), Xe.pure.mov64(0, 2)), Nil{})))))) : Bs()}:
  match is_rem:
    case True{}: {==}
    case False{}: {==}

def DivSlow.mid() -> Bs():
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(133, 11, 11, o), Xe.pure.rr64(133, 11, 11)),
  K.app(Word(8n), [Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)],
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2()),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(0, 3, o), Xe.pure.mov64(0, 3)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2)),
                  Xe.pure.bs(o => Ob.X.div64(11, o), Xe.pure.div64(11)))))))

def DivSlow.sel(is_rem: Bool) -> Bs():
  Bool.pick(Bs(), is_rem,
    Xe.pure.bs(o => Ob.X.mov64(3, 2, o), Xe.pure.mov64(3, 2)),
    Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0)))

def pure.div.slow.bs(+is_rem: Bool, +ctx: Ob.Ctx, +a: U32, +b: U32) ->
  {Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b)) ==
   K.app(Word(8n),
     K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(0, o), Xe.pure.push(0)),
     K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(2, o), Xe.pure.push(2)),
     K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11)),
                     Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))))),
   K.app(Word(8n), DivSlow.mid(),
     K.app(Word(8n), DivSlow.sel(is_rem),
     K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
     K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                     Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))))) : Bs()}:
  -f1: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, Ob.X.push(2, Ob.X.push(0, o))))
  -f2: Ob.Out -> Ob.Out = o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, Ob.X.mov64(0, 3, Ob.Out.bytes([117, 2, 15, 11], Ob.X.rr64(133, 11, 11, o)))))
  -f3: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, a, 3, Ob.X.pop(0, Ob.X.pop(2, Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o))))
  -p1: Xe.Pure(f1) = Xe.pure.then(o => Ob.X.push(0, o), o => Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, Ob.X.push(2, o))),
    Xe.pure.push(0), Xe.pure.then(o => Ob.X.push(2, o), o => Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o)),
      Xe.pure.push(2), Xe.pure.then(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o),
        Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3))))
  -p2: Xe.Pure(f2) = Xe.pure.then(o => Ob.X.rr64(133, 11, 11, o),
    o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, Ob.X.mov64(0, 3, Ob.Out.bytes([117, 2, 15, 11], o)))),
    Xe.pure.rr64(133, 11, 11),
    Xe.pure.then(o => Ob.Out.bytes([117, 2, 15, 11], o),
      o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, Ob.X.mov64(0, 3, o))),
      Xe.pure.bytes([117, 2, 15, 11]),
      Xe.pure.then(o => Ob.X.mov64(0, 3, o), o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, o)),
        Xe.pure.mov64(0, 3), Xe.pure.then(o => Ob.X.rr32(49, 2, 2, o), o => Ob.X.div64(11, o),
          Xe.pure.rr32(49, 2, 2), Xe.pure.div64(11)))))
  -p3: Xe.Pure(f3) = Xe.pure.then(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o),
    o => Ob.Store.slot(ctx, a, 3, Ob.X.pop(0, Ob.X.pop(2, o))),
    Xe.pure.if(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0)),
    Xe.pure.then(o => Ob.X.pop(2, o), o => Ob.Store.slot(ctx, a, 3, Ob.X.pop(0, o)),
      Xe.pure.pop(2), Xe.pure.then(o => Ob.X.pop(0, o), o => Ob.Store.slot(ctx, a, 3, o),
        Xe.pure.pop(0), Xe.pure.store_slot(ctx, a, 3))))
  +e_top: {Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b)) ==
           K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), Xe.pure.bs(f2, p2), Xe.pure.bs(f3, p3))) : Bs()} =
    pure.bs.then3_nested(f1, f2, f3,
      Xe.pure.then(o => Ob.X.push(0, o), o => Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, Ob.X.push(2, o))),
        Xe.pure.push(0), Xe.pure.then(o => Ob.X.push(2, o), o => Ob.Load.slot(ctx, a, 3, Ob.Load.slot(ctx, b, 11, o)),
          Xe.pure.push(2), Xe.pure.then(o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o),
            Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3)))),
      Xe.pure.then(o => Ob.X.rr64(133, 11, 11, o),
        o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, Ob.X.mov64(0, 3, Ob.Out.bytes([117, 2, 15, 11], o)))),
        Xe.pure.rr64(133, 11, 11),
        Xe.pure.then(o => Ob.Out.bytes([117, 2, 15, 11], o),
          o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, Ob.X.mov64(0, 3, o))),
          Xe.pure.bytes([117, 2, 15, 11]),
          Xe.pure.then(o => Ob.X.mov64(0, 3, o), o => Ob.X.div64(11, Ob.X.rr32(49, 2, 2, o)),
            Xe.pure.mov64(0, 3), Xe.pure.then(o => Ob.X.rr32(49, 2, 2, o), o => Ob.X.div64(11, o),
              Xe.pure.rr32(49, 2, 2), Xe.pure.div64(11))))),
      Xe.pure.then(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o),
        o => Ob.Store.slot(ctx, a, 3, Ob.X.pop(0, Ob.X.pop(2, o))),
        Xe.pure.if(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0)),
        Xe.pure.then(o => Ob.X.pop(2, o), o => Ob.Store.slot(ctx, a, 3, Ob.X.pop(0, o)),
          Xe.pure.pop(2), Xe.pure.then(o => Ob.X.pop(0, o), o => Ob.Store.slot(ctx, a, 3, o),
            Xe.pure.pop(0), Xe.pure.store_slot(ctx, a, 3)))))
  +e1 = pure.bs.then4_nested(o => Ob.X.push(0, o), o => Ob.X.push(2, o), o => Ob.Load.slot(ctx, b, 11, o), o => Ob.Load.slot(ctx, a, 3, o),
    Xe.pure.push(0), Xe.pure.push(2), Xe.pure.load_slot(ctx, b, 11), Xe.pure.load_slot(ctx, a, 3))
  +e2: {Xe.pure.bs(f2, p2) == DivSlow.mid() : Bs()} = {==}
  +e3_raw = pure.bs.then4_nested(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o),
    o => Ob.X.pop(2, o), o => Ob.X.pop(0, o), o => Ob.Store.slot(ctx, a, 3, o),
    Xe.pure.if(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0)),
    Xe.pure.pop(2), Xe.pure.pop(0), Xe.pure.store_slot(ctx, a, 3))
  +esel = pure.if.bs(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0))
  +e3 = Equal.trans(Bs(), Xe.pure.bs(f3, p3),
    K.app(Word(8n), Xe.pure.bs(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o),
      Xe.pure.if(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0))),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                      Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))),
    K.app(Word(8n), DivSlow.sel(is_rem),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                      Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))),
    e3_raw,
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), z,
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                      Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))),
      Xe.pure.bs(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), o),
        Xe.pure.if(is_rem, o3 => Ob.X.mov64(3, 2, o3), o3 => Ob.X.mov64(3, 0, o3), Xe.pure.mov64(3, 2), Xe.pure.mov64(3, 0))),
      DivSlow.sel(is_rem), esel))
  %e1 : {Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b)) ==
         K.app(Word(8n), _, K.app(Word(8n), DivSlow.mid(),
           K.app(Word(8n), DivSlow.sel(is_rem),
           K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
           K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                           Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))))) : Bs()}
  %e2 : {Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b)) ==
         K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), _,
           K.app(Word(8n), DivSlow.sel(is_rem),
           K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
           K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                           Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))))))) : Bs()}
  %e3 : {Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b)) ==
         K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), Xe.pure.bs(f2, p2), _)) : Bs()}
  e_top

def step.div.fast.zero(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +wb: Word(64n), +evb: {XE.Regs.get(rs, 1) == wb : Word(64n)}, +hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpTrap(e, rs, xbytes, bits):
  +bs_all = Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem))
  +bs_t = Xe.pure.bs(o => Ob.X.rr64(133, 1, 1, o), Xe.pure.rr64(133, 1, 1))
  +bs_j = {[Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)] : Bs()}
  +bs_u = Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2())
  +bs_rest = K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2)),
    K.app(Word(8n), Xe.pure.bs(o => Ob.X.div64(1, o), Xe.pure.div64(1)),
      Bool.pick(Bs(), is_rem, Xe.pure.bs(o => Ob.X.mov64(0, 2, o), Xe.pure.mov64(0, 2)), Nil{})))
  +bs_2 = K.app(Word(8n), bs_j, K.app(Word(8n), bs_u, bs_rest))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(2n))
  +sp1 = code_span.app(bs_all, bs_t, bs_2, pure.div.fast.bs(is_rem), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs_2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
  +hc_2 = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs_2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
  +sp2 = Mc.code_span.split_k(bs_j, K.app(Word(8n), bs_u, bs_rest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_2)
  +hc_j = p2.fst(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    Mc.CodeSpan(K.app(Word(8n), bs_u, bs_rest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
  +hc_3 = p2.snd(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    Mc.CodeSpan(K.app(Word(8n), bs_u, bs_rest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
  +hc_u = p2.fst(Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2),
    Mc.CodeSpan(bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip2, XW.U64.from_nat(2n))),
    Mc.code_span.split_k(bs_u, bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_3))
  +fl = XW.Flags.logic(64n, wb)
  +hev: {XE.Alu.eval64(XS.AluOp.test{}, XE.Regs.get(rs, 1), XE.Regs.get(rs, 1)) == XE.AluRes{wb, fl, False{}} : XE.AluRes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 1), wb, evb) : {XE.Alu.eval64(XS.AluOp.test{}, _, _) == XE.AluRes{wb, fl, False{}} : XE.AluRes};
     %Equal.sym(Word(64n), Word.and(64n, wb, wb), wb, word.and.self(64n, wb)) : {XE.AluRes{wb, XW.Flags.logic(64n, _), False{}} == XE.AluRes{wb, fl, False{}} : XE.AluRes}; {==})
  +hst1 = step.alu64.f(e, rs, xbytes, bits, 133, XS.AluOp.test{}, 1, 1, wb, fl, dec.op.test, hev, {==}, {==}, cs, hc_t)
  +rs1 = XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
      St.regs.rip.set_flags(XE.Regs.set_rip(rs, rip1), fl), Mc.regs.rip.set_rip(rs, rip1))
  +efl1: {XE.Regs.flags(rs1) == fl : XW.Flags} = regs.flags.set_flags(XE.Regs.set_rip(rs, rip1), fl)
  +hcond: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == False{} : Bool} =
    (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl, efl1) : {XW.Cond.holds(XW.Cond.ne{}, _) == False{} : Bool};
     %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), True{}, hz) : {Bool.not(_) == False{} : Bool}; {==})
  +hst2 = step.jne_rel8_2(e, rs1, xbytes, bits, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_j))
  +rs2 = XE.Regs.set_rip(rs1, Jne2.rip(rs1))
  +ejne: {Jne2.rip(rs1) == rip2 : Word(64n)} =
    (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), False{}, hcond) :
       {Bool.pick(Word(64n), _, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n))) == rip2 : Word(64n)};
     Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs1), rip1, erip1))
  +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), Jne2.rip(rs1), rip2, Mc.regs.rip.set_rip(rs1, Jne2.rip(rs1)), ejne)
  (2n, (Mc.StateOf(e, rs2, xbytes, bits), ({==},
    (XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hst1, hst2),
     Mc.step.ud2(e, rs2, xbytes, bits, cs,
       (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_u))))))

def step.div.fast.nz.tail(is_rem: Bool, +e: Mc.Env, +rs0: XE.Regs, +rs4: XE.Regs, +xbytes: XM.Bytes,
  +bits0: List<&2, Bool>, +bits4: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx,
  +q: Word(64n), +r: Word(64n), +rip4: Word(64n),
  +hst04: XSt.Steps(4n, Mc.StateOf(e, rs0, xbytes, bits0), Mc.StateOf(e, rs4, xbytes, bits4)),
  +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)},
  +erip4_0: {rip4 == Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(12n)) : Word(64n)},
  +hp4: Iv.PinnedRegs(rs4, rsp, rbp),
  +e0: {XE.Regs.get(rs4, 0) == q : Word(64n)}, +e2: {XE.Regs.get(rs4, 2) == r : Word(64n)},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc_tail: Mc.CodeSpan(Bool.pick(Bs(), is_rem, Xe.pure.bs(o => Ob.X.mov64(0, 2, o), Xe.pure.mov64(0, 2)), Nil{}),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
  +el_all: {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem))) == Bool.pick(Nat, is_rem, 15n, 12n) : Nat}) ->
  OpOk(e, rs0, xbytes, bits0, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)),
    Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, Nil{}}):
  match is_rem:
    case False{}:
      (4n, (rs4, (xbytes, (bits4, ({==}, ({==}, (hst04,
        (Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div.fast(False{}, o), Xe.pure.div.fast(False{}))))),
           erip4, (%Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div.fast(False{}, o), Xe.pure.div.fast(False{}))), 12n, el_all) : {rip4 == Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(_)) : Word(64n)}; erip4_0)),
         (hp4, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))), (e0, Unit{})))))))))))
    case True{}:
      +hst5 = Mc.step.mov64(e, rs4, xbytes, bits4, 0, 2, {==}, {==}, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(0, 2, o), Xe.pure.mov64(0, 2)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_tail))
      +rip5_raw = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(3n))
      +rs_r5 = XE.Regs.set_rip(rs4, rip5_raw)
      +rs5 = XE.Regs.set(rs_r5, 0, XE.Regs.get(rs4, 2))
      +erip5: {XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(15n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_raw, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(15n)),
          Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(rs_r5), rip5_raw, St.regs.rip.set(rs_r5, 0, XE.Regs.get(rs4, 2), {==}), Mc.regs.rip.set_rip(rs4, rip5_raw)),
          Equal.trans(Word(64n), rip5_raw, Word.add(64n, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(12n)), XW.U64.from_nat(3n)), Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(15n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(12n)),
              Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(12n)), erip4, erip4_0)),
            Mc.add.rip.assoc(XE.Regs.rip(rs0), 12n, 3n)))
      +hp5 = Iv.pinned.set_reg_other(rs_r5, rsp, rbp, 0, XE.Regs.get(rs4, 2), Iv.pinned.set_rip(rs4, rsp, rbp, rip5_raw, hp4), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +e0_5: {XE.Regs.get(rs5, 0) == r : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs5, 0), XE.Regs.get(rs4, 2), r, St.regs.get.set.eq(rs_r5, 0, XE.Regs.get(rs4, 2), {==}), e2)
      (5n, (rs5, (xbytes, (bits4, ({==}, ({==},
        (XSt.steps.trans(4n, 1n, Mc.StateOf(e, rs0, xbytes, bits0), Mc.StateOf(e, rs4, xbytes, bits4), Mc.StateOf(e, rs5, xbytes, bits4), hst04, hst5),
         ((%Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div.fast(True{}, o), Xe.pure.div.fast(True{}))), 15n, el_all) : {XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(_)) : Word(64n)}; erip5),
          (hp5, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))), (e0_5, Unit{})))))))))))

def div.fast.len(is_rem: Bool) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem))) == Bool.pick(Nat, is_rem, 15n, 12n) : Nat}:
  match is_rem:
    case True{}: {==}
    case False{}: {==}

def step.div.fast.nz(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +q: Word(64n), +r: Word(64n),
  +eva: {XE.Regs.get(rs, 0) == wa : Word(64n)}, +evb: {XE.Regs.get(rs, 1) == wb : Word(64n)},
  +hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool},
  +eq: {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == q : Word(64n)},
  +er: {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == r : Word(64n)},
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)),
    Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, Nil{}}):
  +bs_all = Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem))
  +bs_t = Xe.pure.bs(o => Ob.X.rr64(133, 1, 1, o), Xe.pure.rr64(133, 1, 1))
  +bs_j = {[Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)] : Bs()}
  +bs_u = Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2())
  +bs_x = Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2))
  +bs_d = Xe.pure.bs(o => Ob.X.div64(1, o), Xe.pure.div64(1))
  +bs_m = Bool.pick(Bs(), is_rem, Xe.pure.bs(o => Ob.X.mov64(0, 2, o), Xe.pure.mov64(0, 2)), Nil{})
  +bs_5 = K.app(Word(8n), bs_d, bs_m)
  +bs_4 = K.app(Word(8n), bs_x, bs_5)
  +bs_3 = K.app(Word(8n), bs_u, bs_4)
  +bs_2 = K.app(Word(8n), bs_j, bs_3)
  +rip0 = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(3n))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(2n))
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(2n))
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(2n))
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(3n))
  +sp1 = code_span.app(bs_all, bs_t, bs_2, pure.div.fast.bs(is_rem), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
  +hc_2 = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
  +sp2 = Mc.code_span.split_k(bs_j, bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_2)
  +hc_j = p2.fst(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
  +hc_3 = p2.snd(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
  +hc_4 = p2.snd(Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3),
    Mc.code_span.split_k(bs_u, bs_4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_3))
  +sp4 = Mc.code_span.split_k(bs_x, bs_5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hc_4)
  +hc_x = p2.fst(Mc.CodeSpan(bs_x, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
  +hc_5 = p2.snd(Mc.CodeSpan(bs_x, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
  +sp5 = Mc.code_span.split_k(bs_d, bs_m, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_5)
  +hc_d = p2.fst(Mc.CodeSpan(bs_d, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_m, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
  +hc_m = p2.snd(Mc.CodeSpan(bs_d, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_m, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
  # Step 1: test rcx, rcx
  +fl1 = XW.Flags.logic(64n, wb)
  +hev1: {XE.Alu.eval64(XS.AluOp.test{}, XE.Regs.get(rs, 1), XE.Regs.get(rs, 1)) == XE.AluRes{wb, fl1, False{}} : XE.AluRes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 1), wb, evb) : {XE.Alu.eval64(XS.AluOp.test{}, _, _) == XE.AluRes{wb, fl1, False{}} : XE.AluRes};
     %Equal.sym(Word(64n), Word.and(64n, wb, wb), wb, word.and.self(64n, wb)) : {XE.AluRes{wb, XW.Flags.logic(64n, _), False{}} == XE.AluRes{wb, fl1, False{}} : XE.AluRes}; {==})
  +hst1 = step.alu64.f(e, rs, xbytes, bits, 133, XS.AluOp.test{}, 1, 1, wb, fl1, dec.op.test, hev1, {==}, {==}, cs, hc_t)
  +rs1 = XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1, St.regs.rip.set_flags(XE.Regs.set_rip(rs, rip1), fl1), Mc.regs.rip.set_rip(rs, rip1))
  +hp1 = pinned.set_flags(XE.Regs.set_rip(rs, rip1), rsp, rbp, fl1, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp))
  +eva1: {XE.Regs.get(rs1, 0) == wa : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(XE.Regs.set_rip(rs, rip1), 0), wa, St.regs.get.set_flags(XE.Regs.set_rip(rs, rip1), 0, fl1),
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip1), 0), XE.Regs.get(rs, 0), wa, St.regs.get.set_rip(rs, 0, rip1), eva))
  +evb1: {XE.Regs.get(rs1, 1) == wb : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 1), XE.Regs.get(XE.Regs.set_rip(rs, rip1), 1), wb, St.regs.get.set_flags(XE.Regs.set_rip(rs, rip1), 1, fl1),
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip1), 1), XE.Regs.get(rs, 1), wb, St.regs.get.set_rip(rs, 1, rip1), evb))
  # Step 2: jne +2 (taken -> rip3)
  +hcond: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == True{} : Bool} =
    (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl1, regs.flags.set_flags(XE.Regs.set_rip(rs, rip1), fl1)) : {XW.Cond.holds(XW.Cond.ne{}, _) == True{} : Bool};
     %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), False{}, hnz) : {Bool.not(_) == True{} : Bool}; {==})
  +hst2 = step.jne_rel8_2(e, rs1, xbytes, bits, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_j))
  +rs2 = XE.Regs.set_rip(rs1, Jne2.rip(rs1))
  +ejne: {Jne2.rip(rs1) == rip3 : Word(64n)} =
    (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), True{}, hcond) :
       {Bool.pick(Word(64n), _, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n))) == rip3 : Word(64n)};
     Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), Word.add(64n, rip1, XW.U64.from_nat(4n)), rip3,
       Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), rip1, erip1),
       Equal.sym(Word(64n), rip3, Word.add(64n, rip1, XW.U64.from_nat(4n)), Mc.add.rip.assoc(rip1, 2n, 2n))))
  +erip2: {XE.Regs.rip(rs2) == rip3 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), Jne2.rip(rs1), rip3, Mc.regs.rip.set_rip(rs1, Jne2.rip(rs1)), ejne)
  +hp2 = Iv.pinned.set_rip(rs1, rsp, rbp, Jne2.rip(rs1), hp1)
  +eva2: {XE.Regs.get(rs2, 0) == wa : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), wa, St.regs.get.set_rip(rs1, 0, Jne2.rip(rs1)), eva1)
  +evb2: {XE.Regs.get(rs2, 1) == wb : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 1), wb, St.regs.get.set_rip(rs1, 1, Jne2.rip(rs1)), evb1)
  # Step 3: xor edx, edx
  +fl3 = XW.Flags.logic(32n, Word.zero(32n))
  +hev3: {XE.Alu.eval32(XS.AluOp.xor{}, XE.Regs.get(rs2, 2), XE.Regs.get(rs2, 2)) == XE.AluRes{Word.zero(64n), fl3, True{}} : XE.AluRes} =
    %Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XE.Regs.get(rs2, 2)), XW.U64.lo32(XE.Regs.get(rs2, 2))), Word.zero(32n), xor.self(32n, XW.U64.lo32(XE.Regs.get(rs2, 2)))) :
      {XE.AluRes{Sd.Word.pad(32n, 32n, _), XW.Flags.logic(32n, _), True{}} == XE.AluRes{Word.zero(64n), fl3, True{}} : XE.AluRes}
    {==}
  +hst3 = step.alu32.w(e, rs2, xbytes, bits, 49, XS.AluOp.xor{}, 2, 2, Word.zero(64n), fl3, dec.op.xor, {==}, hev3, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip3, erip2) : Mc.CodeSpan(bs_x, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_x))
  +rip4_raw = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(2n))
  +rs3_f = XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip4_raw), fl3)
  +rs3 = XE.Regs.set(rs3_f, 2, XW.U64.zext32(Word.zero(64n)))
  +erip3: {XE.Regs.rip(rs3) == rip4 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip4_raw, rip4,
      Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs3_f), rip4_raw, St.regs.rip.set(rs3_f, 2, Word.zero(64n), {==}),
        Equal.trans(Word(64n), XE.Regs.rip(rs3_f), XE.Regs.rip(XE.Regs.set_rip(rs2, rip4_raw)), rip4_raw,
          St.regs.rip.set_flags(XE.Regs.set_rip(rs2, rip4_raw), fl3), Mc.regs.rip.set_rip(rs2, rip4_raw))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs2), rip3, erip2))
  +hp3 = Iv.pinned.set_reg_other(rs3_f, rsp, rbp, 2, Word.zero(64n),
    pinned.set_flags(XE.Regs.set_rip(rs2, rip4_raw), rsp, rbp, fl3, Iv.pinned.set_rip(rs2, rsp, rbp, rip4_raw, hp2)), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +eva3: {XE.Regs.get(rs3, 0) == wa : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 0), XE.Regs.get(rs3_f, 0), wa, St.regs.get.set.ne(rs3_f, 2, 0, Word.zero(64n), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs3_f, 0), XE.Regs.get(XE.Regs.set_rip(rs2, rip4_raw), 0), wa, St.regs.get.set_flags(XE.Regs.set_rip(rs2, rip4_raw), 0, fl3),
        Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs2, rip4_raw), 0), XE.Regs.get(rs2, 0), wa, St.regs.get.set_rip(rs2, 0, rip4_raw), eva2)))
  +evb3: {XE.Regs.get(rs3, 1) == wb : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 1), XE.Regs.get(rs3_f, 1), wb, St.regs.get.set.ne(rs3_f, 2, 1, Word.zero(64n), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs3_f, 1), XE.Regs.get(XE.Regs.set_rip(rs2, rip4_raw), 1), wb, St.regs.get.set_flags(XE.Regs.set_rip(rs2, rip4_raw), 1, fl3),
        Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs2, rip4_raw), 1), XE.Regs.get(rs2, 1), wb, St.regs.get.set_rip(rs2, 1, rip4_raw), evb2)))
  +ev2_3: {XE.Regs.get(rs3, 2) == Word.zero(64n) : Word(64n)} = St.regs.get.set.eq(rs3_f, 2, Word.zero(64n), {==})
  # Step 4: div rcx
  +hdiv: {XW.U64.div_u128(XE.Regs.get(rs3, 2), XE.Regs.get(rs3, 0), XE.Regs.get(rs3, 1)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs3, 2), Word.zero(64n), ev2_3) : {XW.U64.div_u128(_, XE.Regs.get(rs3, 0), XE.Regs.get(rs3, 1)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs3, 0), wa, eva3) : {XW.U64.div_u128(Word.zero(64n), _, XE.Regs.get(rs3, 1)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs3, 1), wb, evb3) : {XW.U64.div_u128(Word.zero(64n), wa, _) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %eq : {XW.U64.div_u128(Word.zero(64n), wa, wb) == Some{XW.DivRes{_, r}} : Maybe<&2, XW.DivRes>};
     %er : {XW.U64.div_u128(Word.zero(64n), wa, wb) == Some{XW.DivRes{Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)), _}} : Maybe<&2, XW.DivRes>};
     div_u128.zero(wa, wb, hnz))
  +erip5_0: {rip5 == Word.add(64n, rip0, XW.U64.from_nat(12n)) : Word(64n)} =
    Equal.trans(Word(64n), rip5, Word.add(64n, rip3, XW.U64.from_nat(5n)), Word.add(64n, rip0, XW.U64.from_nat(12n)), Mc.add.rip.assoc(rip3, 2n, 3n),
      Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(5n)), Word.add(64n, rip2, XW.U64.from_nat(7n)), Word.add(64n, rip0, XW.U64.from_nat(12n)), Mc.add.rip.assoc(rip2, 2n, 5n),
        Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(7n)), Word.add(64n, rip1, XW.U64.from_nat(9n)), Word.add(64n, rip0, XW.U64.from_nat(12n)), Mc.add.rip.assoc(rip1, 2n, 7n),
          Mc.add.rip.assoc(rip0, 3n, 9n))))
  use_div64(e, rs3, xbytes, bits, q, r,
    OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, Nil{}}),
    Mc.step.div64.ok(e, rs3, xbytes, bits, 1, {==}, q, r, hdiv, cs,
      (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip4, erip3) : Mc.CodeSpan(bs_d, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_d)),
    +fl4 => +bits4 => hst4 =>
      +rip5_raw = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(3n))
      +rs4_0 = XE.Regs.set(XE.Regs.set_rip(rs3, rip5_raw), 0, q)
      +rs4_2 = XE.Regs.set(rs4_0, 2, r)
      +rs4 = XE.Regs.set_flags(rs4_2, fl4)
      +erip4: {XE.Regs.rip(rs4) == rip5 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), rip5_raw, rip5,
          Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(rs4_2), rip5_raw, St.regs.rip.set_flags(rs4_2, fl4),
            Equal.trans(Word(64n), XE.Regs.rip(rs4_2), XE.Regs.rip(rs4_0), rip5_raw, St.regs.rip.set(rs4_0, 2, r, {==}),
              Equal.trans(Word(64n), XE.Regs.rip(rs4_0), XE.Regs.rip(XE.Regs.set_rip(rs3, rip5_raw)), rip5_raw,
                St.regs.rip.set(XE.Regs.set_rip(rs3, rip5_raw), 0, q, {==}), Mc.regs.rip.set_rip(rs3, rip5_raw)))),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs3), rip4, erip3))
      +hp4 = pinned.set_flags(rs4_2, rsp, rbp, fl4,
        Iv.pinned.set_reg_other(rs4_0, rsp, rbp, 2, r,
          Iv.pinned.set_reg_other(XE.Regs.set_rip(rs3, rip5_raw), rsp, rbp, 0, q, Iv.pinned.set_rip(rs3, rsp, rbp, rip5_raw, hp3), {==}, {==}, {==}, {==}, {==}, {==}, {==}),
          {==}, {==}, {==}, {==}, {==}, {==}, {==}))
      +e0_4: {XE.Regs.get(rs4, 0) == q : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs4, 0), XE.Regs.get(rs4_2, 0), q, St.regs.get.set_flags(rs4_2, 0, fl4),
          Equal.trans(Word(64n), XE.Regs.get(rs4_2, 0), XE.Regs.get(rs4_0, 0), q, St.regs.get.set.ne(rs4_0, 2, 0, r, {==}, {==}, {==}),
            St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip5_raw), 0, q, {==})))
      +e2_4: {XE.Regs.get(rs4, 2) == r : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs4, 2), XE.Regs.get(rs4_2, 2), r, St.regs.get.set_flags(rs4_2, 2, fl4), St.regs.get.set.eq(rs4_0, 2, r, {==}))
      +hst04: XSt.Steps(4n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits4)) =
        XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits4), hst1,
          XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits4), hst2,
            XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits4), hst3, hst4)))
      # Step 5: optional mov rax, rdx
      step.div.fast.nz.tail(is_rem, e, rs, rs4, xbytes, bits, bits4, rsp, rbp, ctx, q, r, rip5,
        hst04, erip4, erip5_0, hp4, e0_4, e2_4, cs, hc_m, div.fast.len(is_rem)))

def DivSlow.p1.bs(+ctx: Ob.Ctx, +a: U32, +b: U32) -> Bs():
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(0, o), Xe.pure.push(0)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(2, o), Xe.pure.push(2)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11)),
                  Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3)))))

def DivSlow.p3.bs(+is_rem: Bool, +ctx: Ob.Ctx, +a: U32) -> Bs():
  K.app(Word(8n), DivSlow.sel(is_rem),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0)),
                  Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3)))))

def DivSlowP1(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>) -> Data:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +rsp1 = Word.sub(64n, rsp, H.W64(0, 8))
  +rsp2 = Word.sub(64n, rsp, H.W64(0, 16))
  Sigma<&2, &2, Nat, k1 =>
  Sigma<&2, &2, XE.Regs, rs4 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_ge(k1, 2n) == True{} : Bool},
    K.P2({Nat.is_le(k1, 6n) == True{} : Bool},
    K.P2(XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xb2, bits)),
    K.P2({XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), DivSlow.p1.bs(ctx, a, b)))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs4, rsp2, rbp),
    K.P2(SlotRegsEx02(rs, rs4),
    K.P2({XE.Regs.get(rs4, 11) == wb : Word(64n)},
    K.P2({XE.Regs.get(rs4, 3) == wa : Word(64n)},
    K.P2(St.CodeSame(xb2, Mc.Env.m0(e)),
    K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
    K.P2({St.Bytes.load64(xb2, rsp2) == XE.Regs.get(rs, 2) : Word(64n)},
    K.P2({St.Bytes.load64(xb2, rsp1) == XE.Regs.get(rs, 0) : Word(64n)},
         Iv.StackRel(rs, xb2, rbp, ctx, rest)))))))))))))>>>

def use_div_p1(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -ctx: Ob.Ctx, -d: U32, -rsp: Word(64n), -rbp: Word(64n),
  -wa: Word(64n), -wb: Word(64n), -rest: List<&2, Sx.Wasm.Value>, -R: Data,
  res: DivSlowP1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest),
  f: @+k1: Nat -> @+rs4: XE.Regs -> @+xb2: XM.Bytes ->
    ({Nat.is_ge(k1, 2n) == True{} : Bool} -> {Nat.is_le(k1, 6n) == True{} : Bool} ->
     XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xb2, bits)) ->
     {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), DivSlow.p1.bs(ctx, U32.sub(d, 2), U32.sub(d, 1))))) : Word(64n)} ->
     Iv.PinnedRegs(rs4, Word.sub(64n, rsp, H.W64(0, 16)), rbp) ->
     SlotRegsEx02(rs, rs4) ->
     {XE.Regs.get(rs4, 11) == wb : Word(64n)} -> {XE.Regs.get(rs4, 3) == wa : Word(64n)} ->
     St.CodeSame(xb2, Mc.Env.m0(e)) ->
     BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) ->
     {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 16))) == XE.Regs.get(rs, 2) : Word(64n)} ->
     {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 8))) == XE.Regs.get(rs, 0) : Word(64n)} ->
     Iv.StackRel(rs, xb2, rbp, ctx, rest) -> R)) -> R:
  (+k1, (+rs4, (+xb2, (hge, (hle, (hst, (erip, (hp, (h02, (h11, (h3, (cs, (hbel, (el2, (el1, hrest))))))))))))))) = res
  f(k1, rs4, xb2, hge, hle, hst, erip, hp, h02, h11, h3, cs, hbel, el2, el1, hrest)

def step.div.slow.p1.push(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc_p0: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.push(0, o), Xe.pure.push(0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_p2: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.push(2, o), Xe.pure.push(2)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n)))) ->
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n)), XW.U64.from_nat(1n)) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, Word.sub(64n, rsp, H.W64(0, 16)), rbp),
    K.P2(SlotRegsEx(rs, rs2, 3),
    K.P2(St.CodeSame(xb2, Mc.Env.m0(e)),
    K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
    K.P2({St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 16))) == XE.Regs.get(rs, 2) : Word(64n)},
    K.P2({St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 8))) == XE.Regs.get(rs, 0) : Word(64n)},
         Iv.StackRel(rs, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}})))))))))>>:
  (+hal, (+hhi, (+hle, +ersp))) = hfs
  (+hnc, (+hlt_ms, _)) = hsf
  +rsp_hi: {U32.is_ge(St.Hi(rsp), 28673) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; slot_addr.hi_ge(rbp, Ob.Frame.slots(ctx), hhi))
  +rsp_le: {XW.U64.le_u(rsp, XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool};
     Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), rbp, XEl.Stack.rsp(), slot_addr.le_rbp(rbp, Ob.Frame.slots(ctx), hhi), hle))
  +rsp_al: St.Aligned8(rsp) =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp, Ob.Frame.slots(ctx), hal))
  +rsp1 = Word.sub(64n, rsp, H.W64(0, 8))
  +rsp2 = Word.sub(64n, rsp, H.W64(0, 16))
  +hr1 = p2.fst(Iv.StackRange(rsp1), {XW.U64.le_u(rsp1, rsp) == True{} : Bool}, sub_small.stack_range(rsp, 8, rsp_hi, rsp_le))
  +hr2 = p2.fst(Iv.StackRange(rsp2), {XW.U64.le_u(rsp2, rsp) == True{} : Bool}, sub_small.stack_range(rsp, 16, rsp_hi, rsp_le))
  +hal1 = Iv.aligned8.sub(rsp, H.W64(0, 8), rsp_al, ({==}, ({==}, {==})))
  +hal2 = Iv.aligned8.sub(rsp, H.W64(0, 16), rsp_al, ({==}, ({==}, {==})))
  +hlt21 = sub16.lt_sub8(rsp, rsp_hi)
  +hle21 = u64.lt.to_le(rsp2, rsp1, hlt21)
  +hne21 = u64.lt.ne_false(rsp2, rsp1, hlt21)
  +hlt1 = sub_small.lt(rsp, 8, rsp_hi, {==})
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(1n))
  +ersp0 = p2.fst({XE.Regs.get(rs, 4) == rsp : Word(64n)}, K.P2({XE.Regs.get(rs, 5) == rbp : Word(64n)}, K.P2({XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)})))), hp)
  +ea1: {Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)) == rsp1 : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), XE.Regs.get(rs, 4), rsp, ersp0)
  +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rsp1, ea1) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
     vmas.can.stack(e, rsp1, 8, False{}, True{}, hr1, {==}))
  +hst1 = Mc.step.push(e, rs, xbytes, bits, 0, {==}, hcan1, cs, hc_p0)
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)))
  +xb1 = St.Bytes.store64(xbytes, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, 0))
  +hb1: BelowEq(xbytes, xb1, rsp1) =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rsp1, ea1) : BelowEq(xbytes, St.Bytes.store64(xbytes, _, XE.Regs.get(rs, 0)), rsp1);
     below.store(xbytes, xbytes, rsp1, rsp1, XE.Regs.get(rs, 0), below.refl(xbytes, rsp1), hal1, hr1, u64.le.refl(rsp1)))
  +cs1 = below.code_same(xbytes, xb1, Mc.Env.m0(e), rsp1, cs, hb1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
      St.regs.rip.set(XE.Regs.set_rip(rs, rip1), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}), Mc.regs.rip.set_rip(rs, rip1))
  +ersp1: {XE.Regs.get(rs1, 4) == rsp1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 4), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rsp1,
      St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}), ea1)
  +hp1 = pinned.set_rsp(XE.Regs.set_rip(rs, rip1), rsp, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rbp, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp))
  +hslots1 = slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}, {==}, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))
  +e2_1: {XE.Regs.get(rs1, 2) == XE.Regs.get(rs, 2) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(XE.Regs.set_rip(rs, rip1), 2), XE.Regs.get(rs, 2),
      St.regs.get.set.ne(XE.Regs.set_rip(rs, rip1), 4, 2, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}), St.regs.get.set_rip(rs, 2, rip1))
  +ea2: {Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)) == rsp2 : Word(64n)} =
    Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), H.W64(0, 8)), Word.sub(64n, rsp1, H.W64(0, 8)), rsp2,
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), XE.Regs.get(rs1, 4), rsp1, ersp1), sub8.sub8(rsp))
  +hcan2: {XM.Vmas.can(Mc.Env.vmas(e), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp2, ea2) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
     vmas.can.stack(e, rsp2, 8, False{}, True{}, hr2, {==}))
  +hst2 = Mc.step.push(e, rs1, xb1, bits, 2, {==}, hcan2, cs1,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(Xe.pure.bs(o => Ob.X.push(2, o), Xe.pure.push(2)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_p2))
  +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(1n))
  +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2_raw), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))
  +xb2 = St.Bytes.store64(xb1, Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs1, 2))
  +hb2: BelowEq(xbytes, xb2, rsp1) =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp2, ea2) : BelowEq(xbytes, St.Bytes.store64(xb1, _, XE.Regs.get(rs1, 2)), rsp1);
     below.store(xbytes, xb1, rsp1, rsp2, XE.Regs.get(rs1, 2), hb1, hal2, hr2, hle21))
  +habove = above_spill.of_lt_rsp(rsp1, rbp, rsp, ctx, d, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}, hhi, ersp, hlt1, hsf,
    (%Equal.sym(Nat, U32.to_nat(d), 2n+List.length(&2, Sx.Wasm.Value, rest), hd_len) : {Nat.is_le(2n+List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(2n+List.length(&2, Sx.Wasm.Value, rest))))
  (rs2, (xb2,
    (XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb2, bits), hst1, hst2),
    (Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_raw, rip2,
       Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(XE.Regs.set_rip(rs1, rip2_raw)), rip2_raw,
         St.regs.rip.set(XE.Regs.set_rip(rs1, rip2_raw), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), {==}), Mc.regs.rip.set_rip(rs1, rip2_raw)),
       Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs1), rip1, erip1)),
    ((%ea2 : Iv.PinnedRegs(rs2, _, rbp);
      pinned.set_rsp(XE.Regs.set_rip(rs1, rip2_raw), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rbp, Iv.pinned.set_rip(rs1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rbp, rip2_raw, hp1))),
    (slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs1, rip2_raw), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), {==}, {==}, slot_regs_eq.set_rip(rs, rs1, rip2_raw, hslots1)),
    (below.code_same(xbytes, xb2, Mc.Env.m0(e), rsp1, cs, hb2),
    (below.widen(xbytes, xb2, rsp1, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx))), rsp_sub8.le_m1(rbp, rsp, ctx, hhi, ersp, hnc, hlt_ms), hb2),
    (Equal.trans(Word(64n), St.Bytes.load64(xb2, rsp2), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2),
       (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp2, ea2) : {St.Bytes.load64(St.Bytes.store64(xb1, _, XE.Regs.get(rs1, 2)), rsp2) == XE.Regs.get(rs1, 2) : Word(64n)};
        St.load64.store64.eq(xb1, rsp2, XE.Regs.get(rs1, 2))), e2_1),
    (Equal.trans(Word(64n), St.Bytes.load64(xb2, rsp1), St.Bytes.load64(xb1, rsp1), XE.Regs.get(rs, 0),
       (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp2, ea2) : {St.Bytes.load64(St.Bytes.store64(xb1, _, XE.Regs.get(rs1, 2)), rsp1) == St.Bytes.load64(xb1, rsp1) : Word(64n)};
        St.load64.store64.ne_aligned(xb1, rsp2, rsp1, XE.Regs.get(rs1, 2), hal2, hal1, hne21)),
       (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), rsp1, ea1) : {St.Bytes.load64(St.Bytes.store64(xbytes, _, XE.Regs.get(rs, 0)), rsp1) == XE.Regs.get(rs, 0) : Word(64n)};
        St.load64.store64.eq(xbytes, rsp1, XE.Regs.get(rs, 0)))),
     stack_rel.below(rs, xbytes, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}, rsp1, hal, habove, hb2, hstk)))))))))))

def use_div_push(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -ctx: Ob.Ctx, -rsp: Word(64n), -rbp: Word(64n), -wa: Word(64n), -wb: Word(64n), -rest: List<&2, Sx.Wasm.Value>, -R: Data,
  res: Sigma<&2, &2, XE.Regs, rs2 =>
    Sigma<&2, &2, XM.Bytes, xb2 =>
      K.P2(XSt.Steps(2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
      K.P2({XE.Regs.rip(rs2) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n)), XW.U64.from_nat(1n)) : Word(64n)},
      K.P2(Iv.PinnedRegs(rs2, Word.sub(64n, rsp, H.W64(0, 16)), rbp),
      K.P2(SlotRegsEx(rs, rs2, 3),
      K.P2(St.CodeSame(xb2, Mc.Env.m0(e)),
      K.P2(BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
      K.P2({St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 16))) == XE.Regs.get(rs, 2) : Word(64n)},
      K.P2({St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 8))) == XE.Regs.get(rs, 0) : Word(64n)},
           Iv.StackRel(rs, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}})))))))))>>,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    (XSt.Steps(2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
     {XE.Regs.rip(rs2) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n)), XW.U64.from_nat(1n)) : Word(64n)} ->
     Iv.PinnedRegs(rs2, Word.sub(64n, rsp, H.W64(0, 16)), rbp) ->
     SlotRegsEx(rs, rs2, 3) -> St.CodeSame(xb2, Mc.Env.m0(e)) ->
     BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) ->
     {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 16))) == XE.Regs.get(rs, 2) : Word(64n)} ->
     {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 8))) == XE.Regs.get(rs, 0) : Word(64n)} ->
     Iv.StackRel(rs, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}) -> R)) -> R:
  (+rs2, (+xb2, (hst, (erip, (hp, (hslots, (cs, (hbel, (el2, (el1, hstk)))))))))) = res
  f(rs2, xb2, hst, erip, hp, hslots, cs, hbel, el2, el1, hstk)

def step.div.slow.p1(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(DivSlow.p1.bs(ctx, U32.sub(d, 2), U32.sub(d, 1)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  DivSlowP1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest):
  (_, (+hhi, (+hle, _))) = hfs
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
  +ef_b = p2.fst({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
    p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
  +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
  +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
    p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
  +bs_p0 = Xe.pure.bs(o => Ob.X.push(0, o), Xe.pure.push(0))
  +bs_p2 = Xe.pure.bs(o => Ob.X.push(2, o), Xe.pure.push(2))
  +bs_lb = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 11, o), Xe.pure.load_slot(ctx, b, 11))
  +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
  +bs_1 = DivSlow.p1.bs(ctx, a, b)
  +l_lb = List.length(&2, Word(8n), bs_lb)
  +l_la = List.length(&2, Word(8n), bs_la)
  +l_1 = List.length(&2, Word(8n), bs_1)
  +rip0 = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(1n))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(1n))
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(l_lb))
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(l_la))
  +el_1: {l_1 == Nat.add(1n, Nat.add(1n, Nat.add(l_lb, l_la))) : Nat} =
    Equal.trans(Nat, l_1, Nat.add(1n, List.length(&2, Word(8n), K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la)))),
      Nat.add(1n, Nat.add(1n, Nat.add(l_lb, l_la))),
      list.len.kapp(Word(8n), bs_p0, K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la))),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), List.length(&2, Word(8n), K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la))), Nat.add(1n, Nat.add(l_lb, l_la)),
        Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la))),
          Nat.add(1n, List.length(&2, Word(8n), K.app(Word(8n), bs_lb, bs_la))), Nat.add(1n, Nat.add(l_lb, l_la)),
          list.len.kapp(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la)),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), List.length(&2, Word(8n), K.app(Word(8n), bs_lb, bs_la)), Nat.add(l_lb, l_la), list.len.kapp(Word(8n), bs_lb, bs_la)))))
  +erip4_1: {rip4 == Word.add(64n, rip0, XW.U64.from_nat(l_1)) : Word(64n)} =
    Equal.trans(Word(64n), rip4, Word.add(64n, rip2, XW.U64.from_nat(Nat.add(l_lb, l_la))), Word.add(64n, rip0, XW.U64.from_nat(l_1)),
      Mc.add.rip.assoc(rip2, l_lb, l_la),
      Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(Nat.add(l_lb, l_la))), Word.add(64n, rip1, XW.U64.from_nat(Nat.add(1n, Nat.add(l_lb, l_la)))),
        Word.add(64n, rip0, XW.U64.from_nat(l_1)), Mc.add.rip.assoc(rip1, 1n, Nat.add(l_lb, l_la)),
        (%Equal.sym(Nat, l_1, Nat.add(1n, Nat.add(1n, Nat.add(l_lb, l_la))), el_1) : {Word.add(64n, rip1, XW.U64.from_nat(Nat.add(1n, Nat.add(l_lb, l_la)))) == Word.add(64n, rip0, XW.U64.from_nat(_)) : Word(64n)};
         Mc.add.rip.assoc(rip0, 1n, Nat.add(1n, Nat.add(l_lb, l_la))))))
  +sp1a = Mc.code_span.split_k(bs_p0, K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc_p0 = p2.fst(Mc.CodeSpan(bs_p0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1a)
  +hc_1b = p2.snd(Mc.CodeSpan(bs_p0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), bs_p2, K.app(Word(8n), bs_lb, bs_la)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1a)
  +sp1b = Mc.code_span.split_k(bs_p2, K.app(Word(8n), bs_lb, bs_la), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_1b)
  +hc_p2 = p2.fst(Mc.CodeSpan(bs_p2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    Mc.CodeSpan(K.app(Word(8n), bs_lb, bs_la), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp1b)
  +hc_1c = p2.snd(Mc.CodeSpan(bs_p2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    Mc.CodeSpan(K.app(Word(8n), bs_lb, bs_la), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp1b)
  +sp1c = Mc.code_span.split_k(bs_lb, bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_1c)
  +hc_lb = p2.fst(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp1c)
  +hc_la = p2.snd(Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp1c)
  +rsp2 = Word.sub(64n, rsp, H.W64(0, 16))
  use_div_push(e, rs, xbytes, bits, ctx, rsp, rbp, wa, wb, rest, DivSlowP1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest),
    step.div.slow.p1.push(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, hd_len, hfs, hsf, hp, hstk, cs, hc_p0, hc_p2),
    +rs2 => +xb2 => hst02 => +erip2 => +hp2 => +hslots2 => +cs2 => hbel2 => el2 => el1 => +hstk_xb2 =>
      +erbp2 = pinned.rbp(rs2, rsp2, rbp, hp2)
      +hrest_xb2 = p2.snd({Iv.SlotVal(rs, xb2, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == wa : Word(64n)}, Iv.StackRel(rs, xb2, rbp, ctx, rest),
        p2.snd({Iv.SlotVal(rs, xb2, rbp, ctx, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) == wb : Word(64n)}, Iv.StackRel(rs, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, rest}), hstk_xb2))
      +hstk2 = stack_rel.of_regs(rs, rs2, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}, hslots2, hstk_xb2)
      +hvb2_raw = p2.fst({Iv.SlotVal(rs2, xb2, rbp, ctx, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) == wb : Word(64n)}, Iv.StackRel(rs2, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, rest}), hstk2)
      +hva2_raw = p2.fst({Iv.SlotVal(rs2, xb2, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == wa : Word(64n)}, Iv.StackRel(rs2, xb2, rbp, ctx, rest),
        p2.snd({Iv.SlotVal(rs2, xb2, rbp, ctx, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) == wb : Word(64n)}, Iv.StackRel(rs2, xb2, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, rest}), hstk2))
      +hvb2: {Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b) == wb : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {Iv.SlotVal(rs2, xb2, _, ctx, b) == wb : Word(64n)}; %ef_b : {Iv.SlotVal(rs2, xb2, rbp, ctx, _) == wb : Word(64n)}; hvb2_raw)
      +rip3_raw = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_lb))
      +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b))
      +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_raw, rip3,
          Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(XE.Regs.set_rip(rs2, rip3_raw)), rip3_raw,
            St.regs.rip.set(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), {==}), Mc.regs.rip.set_rip(rs2, rip3_raw)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_lb)), XE.Regs.rip(rs2), rip2, erip2))
      +hp3 = pinned.set_scratch(XE.Regs.set_rip(rs2, rip3_raw), rsp2, rbp, 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), Iv.pinned.set_rip(rs2, rsp2, rbp, rip3_raw, hp2), Inr{{==}})
      +erbp3 = pinned.rbp(rs3, rsp2, rbp, hp3)
      +hslots3 = slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), {==}, {==}, slot_regs_eq.set_rip(rs, rs2, rip3_raw, hslots2))
      +hr11_3: {XE.Regs.get(rs3, 11) == wb : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 11), Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), wb,
          St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), {==}), hvb2)
      +hva3: {Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a) == wa : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {Iv.SlotVal(rs3, xb2, _, ctx, a) == wa : Word(64n)};
         Equal.trans(Word(64n), Iv.SlotVal(rs3, xb2, rbp, ctx, a), Iv.SlotVal(rs2, xb2, rbp, ctx, a), wa,
           slot_val.of_regs.if(U32.is_lt(a, 8), rs2, rs3, xb2, rbp, ctx, a, {==},
             slot_regs_eq.set_reserved(rs2, XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xb2, XE.Regs.get(rs2, 5), ctx, b), {==}, {==}, slot_regs_eq.set_rip(rs2, rs2, rip3_raw, slot_regs_eq.refl(rs2)))),
           (%ef_a : {Iv.SlotVal(rs2, xb2, rbp, ctx, _) == wa : Word(64n)}; hva2_raw)))
      +rip4_raw = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(l_la))
      +rs4 = XE.Regs.set(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a))
      +erip4: {XE.Regs.rip(rs4) == Word.add(64n, rip0, XW.U64.from_nat(l_1)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, rip0, XW.U64.from_nat(l_1)),
          Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_raw, rip4,
            Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(XE.Regs.set_rip(rs3, rip4_raw)), rip4_raw,
              St.regs.rip.set(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), {==}), Mc.regs.rip.set_rip(rs3, rip4_raw)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_la)), XE.Regs.rip(rs3), rip3, erip3)), erip4_1)
      use_load(e, rs2, xb2, bits, ctx, b, 11, DivSlowP1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest),
        step.load_slot(e, rs2, xb2, bits, ctx, b, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs2, (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_lb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lb)),
        +k3 => hk3 => hst3 =>
          use_load(e, rs3, xb2, bits, ctx, a, 3, DivSlowP1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest),
            step.load_slot(e, rs3, xb2, bits, ctx, a, 3, {==}, {==}, {==},
              (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
              (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
              cs2, (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_la)),
            +k4 => hk4 => hst4 =>
              +k1 = Nat.add(2n, Nat.add(k3, k4))
              (k1, (rs4, (xb2,
                (nat.ge0(Nat.add(k3, k4)),
                (nat.le.add(2n, 2n, Nat.add(k3, k4), 4n, {==}, nat.le.add(k3, 2n, k4, 2n, hk3, hk4)),
                (XSt.steps.trans(2n, Nat.add(k3, k4), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs4, xb2, bits), hst02,
                   XSt.steps.trans(k3, k4, Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs3, xb2, bits), Mc.StateOf(e, rs4, xb2, bits), hst3, hst4)),
                (erip4,
                (pinned.set_scratch(XE.Regs.set_rip(rs3, rip4_raw), rsp2, rbp, 3, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), Iv.pinned.set_rip(rs3, rsp2, rbp, rip4_raw, hp3), Inl{{==}}),
                (slot_regs_ex02.of_eq(rs, rs4, slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), {==}, {==}, slot_regs_eq.set_rip(rs, rs3, rip4_raw, hslots3))),
                (Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_raw), 11), wb,
                   St.regs.get.set.ne(XE.Regs.set_rip(rs3, rip4_raw), 3, 11, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), {==}, {==}, {==}),
                   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_raw), 11), XE.Regs.get(rs3, 11), wb, St.regs.get.set_rip(rs3, 11, rip4_raw), hr11_3)),
                (Equal.trans(Word(64n), XE.Regs.get(rs4, 3), Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), wa,
                   St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xb2, XE.Regs.get(rs3, 5), ctx, a), {==}), hva3),
                (cs2, (hbel2, (el2, (el1, hrest_xb2))))))))))))))))))

def step.div.slow.zero(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o),
                               Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))),
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpTrap(e, rs, xbytes, bits):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +bs_all = Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b))
  +bs_1 = DivSlow.p1.bs(ctx, a, b)
  +bs_3 = DivSlow.p3.bs(is_rem, ctx, a)
  +bs_t = Xe.pure.bs(o => Ob.X.rr64(133, 11, 11, o), Xe.pure.rr64(133, 11, 11))
  +bs_j = {[Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)] : Bs()}
  +bs_u = Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2())
  +bs_mrest = K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(0, 3, o), Xe.pure.mov64(0, 3)),
    K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2)), Xe.pure.bs(o => Ob.X.div64(11, o), Xe.pure.div64(11))))
  +rip0 = XE.Regs.rip(rs)
  +rip4 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_1)))
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(3n))
  +rip6 = Word.add(64n, rip5, XW.U64.from_nat(2n))
  +sp_top = code_span.app(bs_all, bs_1, K.app(Word(8n), DivSlow.mid(), bs_3), pure.div.slow.bs(is_rem, ctx, a, b), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc_1 = p2.fst(Mc.CodeSpan(bs_1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), DivSlow.mid(), bs_3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp_top)
  +hc_23 = p2.snd(Mc.CodeSpan(bs_1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), DivSlow.mid(), bs_3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp_top)
  +hc_mid = p2.fst(Mc.CodeSpan(DivSlow.mid(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
    Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip4, XW.U64.from_nat(15n))),
    Mc.code_span.split_k(DivSlow.mid(), bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_23))
  +spm1 = Mc.code_span.split_k(bs_t, K.app(Word(8n), bs_j, K.app(Word(8n), bs_u, bs_mrest)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_mid)
  +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
    Mc.CodeSpan(K.app(Word(8n), bs_j, K.app(Word(8n), bs_u, bs_mrest)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), spm1)
  +hc_m2 = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
    Mc.CodeSpan(K.app(Word(8n), bs_j, K.app(Word(8n), bs_u, bs_mrest)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), spm1)
  +spm2 = Mc.code_span.split_k(bs_j, K.app(Word(8n), bs_u, bs_mrest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_m2)
  +hc_j = p2.fst(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5),
    Mc.CodeSpan(K.app(Word(8n), bs_u, bs_mrest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6), spm2)
  +hc_m3 = p2.snd(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5),
    Mc.CodeSpan(K.app(Word(8n), bs_u, bs_mrest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6), spm2)
  +hc_u = p2.fst(Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6),
    Mc.CodeSpan(bs_mrest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip6, XW.U64.from_nat(2n))),
    Mc.code_span.split_k(bs_u, bs_mrest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6, hc_m3))
  use_div_p1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, OpTrap(e, rs, xbytes, bits),
    step.div.slow.p1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, hd_len, hfs, hsf, hp, hstk, cs, hc_1),
    +k1 => +rs4 => +xb2 => _ => hk1 => hst1 => +erip4 => _ => _ => hr11_4 => _ => +cs2 => _ => _ => _ => _ =>
      +fl5 = XW.Flags.logic(64n, wb)
      +hev5: {XE.Alu.eval64(XS.AluOp.test{}, XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 11)) == XE.AluRes{wb, fl5, False{}} : XE.AluRes} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), wb, hr11_4) : {XE.Alu.eval64(XS.AluOp.test{}, _, _) == XE.AluRes{wb, fl5, False{}} : XE.AluRes};
         %Equal.sym(Word(64n), Word.and(64n, wb, wb), wb, word.and.self(64n, wb)) : {XE.AluRes{wb, XW.Flags.logic(64n, _), False{}} == XE.AluRes{wb, fl5, False{}} : XE.AluRes}; {==})
      +hst5 = step.alu64.f(e, rs4, xb2, bits, 133, XS.AluOp.test{}, 11, 11, wb, fl5, dec.op.test, hev5, {==}, {==}, cs2,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_t))
      +rip5_raw = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(3n))
      +rs5 = XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_raw), fl5)
      +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_raw, rip5,
          Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(XE.Regs.set_rip(rs4, rip5_raw)), rip5_raw,
            St.regs.rip.set_flags(XE.Regs.set_rip(rs4, rip5_raw), fl5), Mc.regs.rip.set_rip(rs4, rip5_raw)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs4), rip4, erip4))
      +hcond5: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)) == False{} : Bool} =
        (%Equal.sym(XW.Flags, XE.Regs.flags(rs5), fl5, regs.flags.set_flags(XE.Regs.set_rip(rs4, rip5_raw), fl5)) : {XW.Cond.holds(XW.Cond.ne{}, _) == False{} : Bool};
         %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), True{}, hz) : {Bool.not(_) == False{} : Bool}; {==})
      +hst6 = step.jne_rel8_2(e, rs5, xb2, bits, cs2,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_j))
      +rs6 = XE.Regs.set_rip(rs5, Jne2.rip(rs5))
      +erip6: {XE.Regs.rip(rs6) == rip6 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs6), Jne2.rip(rs5), rip6, Mc.regs.rip.set_rip(rs5, Jne2.rip(rs5)),
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)), False{}, hcond5) :
             {Bool.pick(Word(64n), _, Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(2n))) == rip6 : Word(64n)};
           Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs5), rip5, erip5)))
      (Nat.add(k1, 2n), (Mc.StateOf(e, rs6, xb2, bits),
        (K.le.trans(Nat.add(k1, 2n), 8n, 10n, nat.le.add(k1, 6n, 2n, 2n, hk1, {==}), {==}),
         (XSt.steps.trans(k1, 2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), hst1,
            XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), hst5, hst6)),
          Mc.step.ud2(e, rs6, xb2, bits, cs2,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs6), rip6, erip6) : Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_u)))))))

def DivSlowP2(+e: Mc.Env, +rs0: XE.Regs, +rs4: XE.Regs, +xb2: XM.Bytes, +bits: List<&2, Bool>,
  +rsp2: Word(64n), +rbp: Word(64n), +q: Word(64n), +r: Word(64n)) -> Data:
  Sigma<&2, &2, XE.Regs, rs9 =>
  Sigma<&2, &2, List<&2, Bool>, bits9 =>
    K.P2(XSt.Steps(5n, Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9)),
    K.P2({XE.Regs.rip(rs9) == Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(15n)) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs9, rsp2, rbp),
    K.P2(SlotRegsEx02(rs0, rs9),
    K.P2({XE.Regs.get(rs9, 0) == q : Word(64n)},
         {XE.Regs.get(rs9, 2) == r : Word(64n)})))))>>

def use_div_p2(-e: Mc.Env, -rs0: XE.Regs, -rs4: XE.Regs, -xb2: XM.Bytes, -bits: List<&2, Bool>,
  -rsp2: Word(64n), -rbp: Word(64n), -q: Word(64n), -r: Word(64n), -R: Data,
  res: DivSlowP2(e, rs0, rs4, xb2, bits, rsp2, rbp, q, r),
  f: @+rs9: XE.Regs -> @+bits9: List<&2, Bool> ->
    (XSt.Steps(5n, Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9)) ->
     {XE.Regs.rip(rs9) == Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(15n)) : Word(64n)} ->
     Iv.PinnedRegs(rs9, rsp2, rbp) -> SlotRegsEx02(rs0, rs9) ->
     {XE.Regs.get(rs9, 0) == q : Word(64n)} -> {XE.Regs.get(rs9, 2) == r : Word(64n)} -> R)) -> R:
  (+rs9, (+bits9, (hst, (erip, (hp, (h02, (e0, e2))))))) = res
  f(rs9, bits9, hst, erip, hp, h02, e0, e2)

def step.div.slow.p2(+e: Mc.Env, +rs0: XE.Regs, +rs4: XE.Regs, +xb2: XM.Bytes, +bits: List<&2, Bool>,
  +rsp2: Word(64n), +rbp: Word(64n), +wa: Word(64n), +wb: Word(64n), +q: Word(64n), +r: Word(64n),
  +hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool},
  +eq: {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == q : Word(64n)},
  +er: {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == r : Word(64n)},
  +hp4: Iv.PinnedRegs(rs4, rsp2, rbp), +h02_4: SlotRegsEx02(rs0, rs4),
  +hr11_4: {XE.Regs.get(rs4, 11) == wb : Word(64n)}, +hr3_4: {XE.Regs.get(rs4, 3) == wa : Word(64n)},
  +cs2: St.CodeSame(xb2, Mc.Env.m0(e)),
  +hc_mid: Mc.CodeSpan(DivSlow.mid(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4))) ->
  DivSlowP2(e, rs0, rs4, xb2, bits, rsp2, rbp, q, r):
  +bs_t = Xe.pure.bs(o => Ob.X.rr64(133, 11, 11, o), Xe.pure.rr64(133, 11, 11))
  +bs_j = {[Sd.Byte.from_u32(117), Sd.Byte.from_u32(2)] : Bs()}
  +bs_u = Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2())
  +bs_m03 = Xe.pure.bs(o => Ob.X.mov64(0, 3, o), Xe.pure.mov64(0, 3))
  +bs_x22 = Xe.pure.bs(o => Ob.X.rr32(49, 2, 2, o), Xe.pure.rr32(49, 2, 2))
  +bs_d11 = Xe.pure.bs(o => Ob.X.div64(11, o), Xe.pure.div64(11))
  +bs_m4 = K.app(Word(8n), bs_x22, bs_d11)
  +bs_m3 = K.app(Word(8n), bs_m03, bs_m4)
  +bs_m2 = K.app(Word(8n), bs_u, bs_m3)
  +bs_m1 = K.app(Word(8n), bs_j, bs_m2)
  +rip4 = XE.Regs.rip(rs4)
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(3n))
  +rip6 = Word.add(64n, rip5, XW.U64.from_nat(2n))
  +rip7 = Word.add(64n, rip6, XW.U64.from_nat(2n))
  +rip8 = Word.add(64n, rip7, XW.U64.from_nat(3n))
  +rip9 = Word.add(64n, rip8, XW.U64.from_nat(2n))
  +rip10 = Word.add(64n, rip9, XW.U64.from_nat(3n))
  +erip10_4: {rip10 == Word.add(64n, rip4, XW.U64.from_nat(15n)) : Word(64n)} =
    Equal.trans(Word(64n), rip10, Word.add(64n, rip8, XW.U64.from_nat(5n)), Word.add(64n, rip4, XW.U64.from_nat(15n)), Mc.add.rip.assoc(rip8, 2n, 3n),
      Equal.trans(Word(64n), Word.add(64n, rip8, XW.U64.from_nat(5n)), Word.add(64n, rip7, XW.U64.from_nat(8n)), Word.add(64n, rip4, XW.U64.from_nat(15n)), Mc.add.rip.assoc(rip7, 3n, 5n),
        Equal.trans(Word(64n), Word.add(64n, rip7, XW.U64.from_nat(8n)), Word.add(64n, rip6, XW.U64.from_nat(10n)), Word.add(64n, rip4, XW.U64.from_nat(15n)), Mc.add.rip.assoc(rip6, 2n, 8n),
          Equal.trans(Word(64n), Word.add(64n, rip6, XW.U64.from_nat(10n)), Word.add(64n, rip5, XW.U64.from_nat(12n)), Word.add(64n, rip4, XW.U64.from_nat(15n)), Mc.add.rip.assoc(rip5, 2n, 10n),
            Mc.add.rip.assoc(rip4, 3n, 12n)))))
  +spm1 = Mc.code_span.split_k(bs_t, bs_m1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_mid)
  +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_m1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), spm1)
  +hc_m1 = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_m1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), spm1)
  +spm2 = Mc.code_span.split_k(bs_j, bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_m1)
  +hc_j = p2.fst(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), Mc.CodeSpan(bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6), spm2)
  +hc_m2 = p2.snd(Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), Mc.CodeSpan(bs_m2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6), spm2)
  +hc_m3 = p2.snd(Mc.CodeSpan(bs_u, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6), Mc.CodeSpan(bs_m3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip7),
    Mc.code_span.split_k(bs_u, bs_m3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6, hc_m2))
  +spm4 = Mc.code_span.split_k(bs_m03, bs_m4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip7, hc_m3)
  +hc_m03 = p2.fst(Mc.CodeSpan(bs_m03, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip7), Mc.CodeSpan(bs_m4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8), spm4)
  +hc_m4 = p2.snd(Mc.CodeSpan(bs_m03, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip7), Mc.CodeSpan(bs_m4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8), spm4)
  +spm5 = Mc.code_span.split_k(bs_x22, bs_d11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8, hc_m4)
  +hc_x22 = p2.fst(Mc.CodeSpan(bs_x22, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8), Mc.CodeSpan(bs_d11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip9), spm5)
  +hc_d11 = p2.snd(Mc.CodeSpan(bs_x22, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8), Mc.CodeSpan(bs_d11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip9), spm5)
  # test r11, r11
  +fl5 = XW.Flags.logic(64n, wb)
  +hev5: {XE.Alu.eval64(XS.AluOp.test{}, XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 11)) == XE.AluRes{wb, fl5, False{}} : XE.AluRes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), wb, hr11_4) : {XE.Alu.eval64(XS.AluOp.test{}, _, _) == XE.AluRes{wb, fl5, False{}} : XE.AluRes};
     %Equal.sym(Word(64n), Word.and(64n, wb, wb), wb, word.and.self(64n, wb)) : {XE.AluRes{wb, XW.Flags.logic(64n, _), False{}} == XE.AluRes{wb, fl5, False{}} : XE.AluRes}; {==})
  +hst5 = step.alu64.f(e, rs4, xb2, bits, 133, XS.AluOp.test{}, 11, 11, wb, fl5, dec.op.test, hev5, {==}, {==}, cs2, hc_t)
  +rs5 = XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5), fl5)
  +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(XE.Regs.set_rip(rs4, rip5)), rip5, St.regs.rip.set_flags(XE.Regs.set_rip(rs4, rip5), fl5), Mc.regs.rip.set_rip(rs4, rip5))
  +hp5 = pinned.set_flags(XE.Regs.set_rip(rs4, rip5), rsp2, rbp, fl5, Iv.pinned.set_rip(rs4, rsp2, rbp, rip5, hp4))
  +h02_5 = slot_regs_ex02.set_flags(rs0, XE.Regs.set_rip(rs4, rip5), fl5, slot_regs_ex02.set_rip(rs0, rs4, rip5, h02_4))
  +hr11_5: {XE.Regs.get(rs5, 11) == wb : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs5, 11), XE.Regs.get(XE.Regs.set_rip(rs4, rip5), 11), wb, St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5), 11, fl5),
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs4, rip5), 11), XE.Regs.get(rs4, 11), wb, St.regs.get.set_rip(rs4, 11, rip5), hr11_4))
  +hr3_5: {XE.Regs.get(rs5, 3) == wa : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs5, 3), XE.Regs.get(XE.Regs.set_rip(rs4, rip5), 3), wa, St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5), 3, fl5),
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs4, rip5), 3), XE.Regs.get(rs4, 3), wa, St.regs.get.set_rip(rs4, 3, rip5), hr3_4))
  # jne +2 (taken -> rip7)
  +hcond5: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)) == True{} : Bool} =
    (%Equal.sym(XW.Flags, XE.Regs.flags(rs5), fl5, regs.flags.set_flags(XE.Regs.set_rip(rs4, rip5), fl5)) : {XW.Cond.holds(XW.Cond.ne{}, _) == True{} : Bool};
     %Equal.sym(Bool, Sd.Word.is_zero(64n, wb), False{}, hnz) : {Bool.not(_) == True{} : Bool}; {==})
  +hst6 = step.jne_rel8_2(e, rs5, xb2, bits, cs2,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(bs_j, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_j))
  +rs6 = XE.Regs.set_rip(rs5, Jne2.rip(rs5))
  +erip6: {XE.Regs.rip(rs6) == rip7 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs6), Jne2.rip(rs5), rip7, Mc.regs.rip.set_rip(rs5, Jne2.rip(rs5)),
      (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)), True{}, hcond5) :
         {Bool.pick(Word(64n), _, Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(2n))) == rip7 : Word(64n)};
       Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n)), Word.add(64n, rip5, XW.U64.from_nat(4n)), rip7,
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs5), rip5, erip5),
         Equal.sym(Word(64n), rip7, Word.add(64n, rip5, XW.U64.from_nat(4n)), Mc.add.rip.assoc(rip5, 2n, 2n)))))
  +hp6 = Iv.pinned.set_rip(rs5, rsp2, rbp, Jne2.rip(rs5), hp5)
  +h02_6 = slot_regs_ex02.set_rip(rs0, rs5, Jne2.rip(rs5), h02_5)
  +hr11_6: {XE.Regs.get(rs6, 11) == wb : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 11), XE.Regs.get(rs5, 11), wb, St.regs.get.set_rip(rs5, 11, Jne2.rip(rs5)), hr11_5)
  +hr3_6: {XE.Regs.get(rs6, 3) == wa : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 3), XE.Regs.get(rs5, 3), wa, St.regs.get.set_rip(rs5, 3, Jne2.rip(rs5)), hr3_5)
  # mov rax, rbx
  +hst7 = Mc.step.mov64(e, rs6, xb2, bits, 0, 3, {==}, {==}, cs2,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs6), rip7, erip6) : Mc.CodeSpan(bs_m03, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_m03))
  +rip8_raw = Word.add(64n, XE.Regs.rip(rs6), XW.U64.from_nat(3n))
  +rs7 = XE.Regs.set(XE.Regs.set_rip(rs6, rip8_raw), 0, XE.Regs.get(rs6, 3))
  +erip7: {XE.Regs.rip(rs7) == rip8 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs7), rip8_raw, rip8,
      Equal.trans(Word(64n), XE.Regs.rip(rs7), XE.Regs.rip(XE.Regs.set_rip(rs6, rip8_raw)), rip8_raw,
        St.regs.rip.set(XE.Regs.set_rip(rs6, rip8_raw), 0, XE.Regs.get(rs6, 3), {==}), Mc.regs.rip.set_rip(rs6, rip8_raw)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs6), rip7, erip6))
  +hp7 = Iv.pinned.set_reg_other(XE.Regs.set_rip(rs6, rip8_raw), rsp2, rbp, 0, XE.Regs.get(rs6, 3), Iv.pinned.set_rip(rs6, rsp2, rbp, rip8_raw, hp6), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +h02_7 = slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs6, rip8_raw), 0, XE.Regs.get(rs6, 3), {==}, {==}, {==}, {==}, {==}, {==}, {==}, slot_regs_ex02.set_rip(rs0, rs6, rip8_raw, h02_6))
  +hr11_7: {XE.Regs.get(rs7, 11) == wb : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs7, 11), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_raw), 11), wb,
      St.regs.get.set.ne(XE.Regs.set_rip(rs6, rip8_raw), 0, 11, XE.Regs.get(rs6, 3), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_raw), 11), XE.Regs.get(rs6, 11), wb, St.regs.get.set_rip(rs6, 11, rip8_raw), hr11_6))
  +hr0_7: {XE.Regs.get(rs7, 0) == wa : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs7, 0), XE.Regs.get(rs6, 3), wa, St.regs.get.set.eq(XE.Regs.set_rip(rs6, rip8_raw), 0, XE.Regs.get(rs6, 3), {==}), hr3_6)
  # xor edx, edx
  +fl8 = XW.Flags.logic(32n, Word.zero(32n))
  +hev8: {XE.Alu.eval32(XS.AluOp.xor{}, XE.Regs.get(rs7, 2), XE.Regs.get(rs7, 2)) == XE.AluRes{Word.zero(64n), fl8, True{}} : XE.AluRes} =
    %Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XE.Regs.get(rs7, 2)), XW.U64.lo32(XE.Regs.get(rs7, 2))), Word.zero(32n), xor.self(32n, XW.U64.lo32(XE.Regs.get(rs7, 2)))) :
      {XE.AluRes{Sd.Word.pad(32n, 32n, _), XW.Flags.logic(32n, _), True{}} == XE.AluRes{Word.zero(64n), fl8, True{}} : XE.AluRes}
    {==}
  +hst8 = step.alu32.w(e, rs7, xb2, bits, 49, XS.AluOp.xor{}, 2, 2, Word.zero(64n), fl8, dec.op.xor, {==}, hev8, {==}, {==}, cs2,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs7), rip8, erip7) : Mc.CodeSpan(bs_x22, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_x22))
  +rip9_raw = Word.add(64n, XE.Regs.rip(rs7), XW.U64.from_nat(2n))
  +rs8_f = XE.Regs.set_flags(XE.Regs.set_rip(rs7, rip9_raw), fl8)
  +rs8 = XE.Regs.set(rs8_f, 2, XW.U64.zext32(Word.zero(64n)))
  +erip8: {XE.Regs.rip(rs8) == rip9 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs8), rip9_raw, rip9,
      Equal.trans(Word(64n), XE.Regs.rip(rs8), XE.Regs.rip(rs8_f), rip9_raw, St.regs.rip.set(rs8_f, 2, Word.zero(64n), {==}),
        Equal.trans(Word(64n), XE.Regs.rip(rs8_f), XE.Regs.rip(XE.Regs.set_rip(rs7, rip9_raw)), rip9_raw,
          St.regs.rip.set_flags(XE.Regs.set_rip(rs7, rip9_raw), fl8), Mc.regs.rip.set_rip(rs7, rip9_raw))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs7), rip8, erip7))
  +hp8 = Iv.pinned.set_reg_other(rs8_f, rsp2, rbp, 2, Word.zero(64n),
    pinned.set_flags(XE.Regs.set_rip(rs7, rip9_raw), rsp2, rbp, fl8, Iv.pinned.set_rip(rs7, rsp2, rbp, rip9_raw, hp7)), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +h02_8 = slot_regs_ex02.set_other(rs0, rs8_f, 2, Word.zero(64n), {==}, {==}, {==}, {==}, {==}, {==}, {==},
    slot_regs_ex02.set_flags(rs0, XE.Regs.set_rip(rs7, rip9_raw), fl8, slot_regs_ex02.set_rip(rs0, rs7, rip9_raw, h02_7)))
  +hr11_8: {XE.Regs.get(rs8, 11) == wb : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs8, 11), XE.Regs.get(rs8_f, 11), wb, St.regs.get.set.ne(rs8_f, 2, 11, Word.zero(64n), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs8_f, 11), XE.Regs.get(XE.Regs.set_rip(rs7, rip9_raw), 11), wb, St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip9_raw), 11, fl8),
        Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs7, rip9_raw), 11), XE.Regs.get(rs7, 11), wb, St.regs.get.set_rip(rs7, 11, rip9_raw), hr11_7)))
  +hr0_8: {XE.Regs.get(rs8, 0) == wa : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs8, 0), XE.Regs.get(rs8_f, 0), wa, St.regs.get.set.ne(rs8_f, 2, 0, Word.zero(64n), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs8_f, 0), XE.Regs.get(XE.Regs.set_rip(rs7, rip9_raw), 0), wa, St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip9_raw), 0, fl8),
        Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs7, rip9_raw), 0), XE.Regs.get(rs7, 0), wa, St.regs.get.set_rip(rs7, 0, rip9_raw), hr0_7)))
  +hr2_8: {XE.Regs.get(rs8, 2) == Word.zero(64n) : Word(64n)} = St.regs.get.set.eq(rs8_f, 2, Word.zero(64n), {==})
  # div r11
  +hdiv: {XW.U64.div_u128(XE.Regs.get(rs8, 2), XE.Regs.get(rs8, 0), XE.Regs.get(rs8, 11)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs8, 2), Word.zero(64n), hr2_8) : {XW.U64.div_u128(_, XE.Regs.get(rs8, 0), XE.Regs.get(rs8, 11)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs8, 0), wa, hr0_8) : {XW.U64.div_u128(Word.zero(64n), _, XE.Regs.get(rs8, 11)) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs8, 11), wb, hr11_8) : {XW.U64.div_u128(Word.zero(64n), wa, _) == Some{XW.DivRes{q, r}} : Maybe<&2, XW.DivRes>};
     %eq : {XW.U64.div_u128(Word.zero(64n), wa, wb) == Some{XW.DivRes{_, r}} : Maybe<&2, XW.DivRes>};
     %er : {XW.U64.div_u128(Word.zero(64n), wa, wb) == Some{XW.DivRes{Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)), _}} : Maybe<&2, XW.DivRes>};
     div_u128.zero(wa, wb, hnz))
  use_div64(e, rs8, xb2, bits, q, r, DivSlowP2(e, rs0, rs4, xb2, bits, rsp2, rbp, q, r),
    Mc.step.div64.ok(e, rs8, xb2, bits, 11, {==}, q, r, hdiv, cs2,
      (%Equal.sym(Word(64n), XE.Regs.rip(rs8), rip9, erip8) : Mc.CodeSpan(bs_d11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_d11)),
    +fl9 => +bits9 => hst9 =>
      +rip10_raw = Word.add(64n, XE.Regs.rip(rs8), XW.U64.from_nat(3n))
      +rs9_0 = XE.Regs.set(XE.Regs.set_rip(rs8, rip10_raw), 0, q)
      +rs9_2 = XE.Regs.set(rs9_0, 2, r)
      +rs9 = XE.Regs.set_flags(rs9_2, fl9)
      (rs9, (bits9,
        (XSt.steps.trans(1n, 4n, Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9), hst5,
           XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9), hst6,
             XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs6, xb2, bits), Mc.StateOf(e, rs7, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9), hst7,
               XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs7, xb2, bits), Mc.StateOf(e, rs8, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9), hst8, hst9)))),
        (Equal.trans(Word(64n), XE.Regs.rip(rs9), rip10, Word.add(64n, rip4, XW.U64.from_nat(15n)),
           Equal.trans(Word(64n), XE.Regs.rip(rs9), rip10_raw, rip10,
             Equal.trans(Word(64n), XE.Regs.rip(rs9), XE.Regs.rip(rs9_2), rip10_raw, St.regs.rip.set_flags(rs9_2, fl9),
               Equal.trans(Word(64n), XE.Regs.rip(rs9_2), XE.Regs.rip(rs9_0), rip10_raw, St.regs.rip.set(rs9_0, 2, r, {==}),
                 Equal.trans(Word(64n), XE.Regs.rip(rs9_0), XE.Regs.rip(XE.Regs.set_rip(rs8, rip10_raw)), rip10_raw,
                   St.regs.rip.set(XE.Regs.set_rip(rs8, rip10_raw), 0, q, {==}), Mc.regs.rip.set_rip(rs8, rip10_raw)))),
             Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs8), rip9, erip8)), erip10_4),
        (pinned.set_flags(rs9_2, rsp2, rbp, fl9,
           Iv.pinned.set_reg_other(rs9_0, rsp2, rbp, 2, r,
             Iv.pinned.set_reg_other(XE.Regs.set_rip(rs8, rip10_raw), rsp2, rbp, 0, q, Iv.pinned.set_rip(rs8, rsp2, rbp, rip10_raw, hp8), {==}, {==}, {==}, {==}, {==}, {==}, {==}),
             {==}, {==}, {==}, {==}, {==}, {==}, {==})),
        (slot_regs_ex02.set_flags(rs0, rs9_2, fl9,
           slot_regs_ex02.set_other(rs0, rs9_0, 2, r, {==}, {==}, {==}, {==}, {==}, {==}, {==},
             slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs8, rip10_raw), 0, q, {==}, {==}, {==}, {==}, {==}, {==}, {==},
               slot_regs_ex02.set_rip(rs0, rs8, rip10_raw, h02_8)))),
        (Equal.trans(Word(64n), XE.Regs.get(rs9, 0), XE.Regs.get(rs9_2, 0), q, St.regs.get.set_flags(rs9_2, 0, fl9),
           Equal.trans(Word(64n), XE.Regs.get(rs9_2, 0), XE.Regs.get(rs9_0, 0), q, St.regs.get.set.ne(rs9_0, 2, 0, r, {==}, {==}, {==}),
             St.regs.get.set.eq(XE.Regs.set_rip(rs8, rip10_raw), 0, q, {==}))),
         Equal.trans(Word(64n), XE.Regs.get(rs9, 2), XE.Regs.get(rs9_2, 2), r, St.regs.get.set_flags(rs9_2, 2, fl9), St.regs.get.set.eq(rs9_0, 2, r, {==}))))))))))

def step.div.slow.nz.sel(is_rem: Bool, +e: Mc.Env, +rs0: XE.Regs, +rs9: XE.Regs, +xb2: XM.Bytes, +bits9: List<&2, Bool>,
  +rsp2: Word(64n), +rbp: Word(64n), +q: Word(64n), +r: Word(64n),
  +hp9: Iv.PinnedRegs(rs9, rsp2, rbp),
  +h02_9: SlotRegsEx02(rs0, rs9), +e0: {XE.Regs.get(rs9, 0) == q : Word(64n)}, +e2: {XE.Regs.get(rs9, 2) == r : Word(64n)},
  +cs2: St.CodeSame(xb2, Mc.Env.m0(e)),
  +hc_sel: Mc.CodeSpan(DivSlow.sel(is_rem), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs9))) ->
  Sigma<&2, &2, XE.Regs, rs10 =>
    K.P2(XSt.Steps(1n, Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs10, xb2, bits9)),
    K.P2({XE.Regs.rip(rs10) == Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(3n)) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs10, rsp2, rbp),
    K.P2(SlotRegsEx02(rs0, rs10),
         {XE.Regs.get(rs10, 3) == Bool.pick(Word(64n), is_rem, r, q) : Word(64n)}))))>:
  match is_rem:
    case True{}:
      +rip10_raw = Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(3n))
      +rs10 = XE.Regs.set(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 2))
      (rs10, (Mc.step.mov64(e, rs9, xb2, bits9, 3, 2, {==}, {==}, cs2, hc_sel),
        (Equal.trans(Word(64n), XE.Regs.rip(rs10), XE.Regs.rip(XE.Regs.set_rip(rs9, rip10_raw)), rip10_raw,
           St.regs.rip.set(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 2), {==}), Mc.regs.rip.set_rip(rs9, rip10_raw)),
         (pinned.set_scratch(XE.Regs.set_rip(rs9, rip10_raw), rsp2, rbp, 3, XE.Regs.get(rs9, 2), Iv.pinned.set_rip(rs9, rsp2, rbp, rip10_raw, hp9), Inl{{==}}),
          (slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 2), {==}, {==}, {==}, {==}, {==}, {==}, {==}, slot_regs_ex02.set_rip(rs0, rs9, rip10_raw, h02_9)),
           Equal.trans(Word(64n), XE.Regs.get(rs10, 3), XE.Regs.get(rs9, 2), r, St.regs.get.set.eq(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 2), {==}), e2))))))
    case False{}:
      +rip10_raw = Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(3n))
      +rs10 = XE.Regs.set(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 0))
      (rs10, (Mc.step.mov64(e, rs9, xb2, bits9, 3, 0, {==}, {==}, cs2, hc_sel),
        (Equal.trans(Word(64n), XE.Regs.rip(rs10), XE.Regs.rip(XE.Regs.set_rip(rs9, rip10_raw)), rip10_raw,
           St.regs.rip.set(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 0), {==}), Mc.regs.rip.set_rip(rs9, rip10_raw)),
         (pinned.set_scratch(XE.Regs.set_rip(rs9, rip10_raw), rsp2, rbp, 3, XE.Regs.get(rs9, 0), Iv.pinned.set_rip(rs9, rsp2, rbp, rip10_raw, hp9), Inl{{==}}),
          (slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 0), {==}, {==}, {==}, {==}, {==}, {==}, {==}, slot_regs_ex02.set_rip(rs0, rs9, rip10_raw, h02_9)),
           Equal.trans(Word(64n), XE.Regs.get(rs10, 3), XE.Regs.get(rs9, 0), q, St.regs.get.set.eq(XE.Regs.set_rip(rs9, rip10_raw), 3, XE.Regs.get(rs9, 0), {==}), e0))))))

def use_div_sel(-is_rem: Bool, -e: Mc.Env, -rs0: XE.Regs, -rs9: XE.Regs, -xb2: XM.Bytes, -bits9: List<&2, Bool>,
  -rsp2: Word(64n), -rbp: Word(64n), -q: Word(64n), -r: Word(64n), -R: Data,
  res: Sigma<&2, &2, XE.Regs, rs10 =>
    K.P2(XSt.Steps(1n, Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs10, xb2, bits9)),
    K.P2({XE.Regs.rip(rs10) == Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(3n)) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs10, rsp2, rbp),
    K.P2(SlotRegsEx02(rs0, rs10),
         {XE.Regs.get(rs10, 3) == Bool.pick(Word(64n), is_rem, r, q) : Word(64n)}))))>,
  f: @+rs10: XE.Regs -> (XSt.Steps(1n, Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs10, xb2, bits9)) ->
    {XE.Regs.rip(rs10) == Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(3n)) : Word(64n)} ->
    Iv.PinnedRegs(rs10, rsp2, rbp) -> SlotRegsEx02(rs0, rs10) ->
    {XE.Regs.get(rs10, 3) == Bool.pick(Word(64n), is_rem, r, q) : Word(64n)} -> R)) -> R:
  (+rs10, (hst, (erip, (hp, (h02, hres))))) = res
  f(rs10, hst, erip, hp, h02, hres)

def div_sel.len(is_rem: Bool) -> {List.length(&2, Word(8n), DivSlow.sel(is_rem)) == 3n : Nat}:
  match is_rem:
    case True{}: {==}
    case False{}: {==}

def DivSlowP3(+is_rem: Bool, +e: Mc.Env, +rs9: XE.Regs, +xb2: XM.Bytes, +bits9: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n), +vres: Word(64n), +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k3 =>
  Sigma<&2, &2, XE.Regs, rs13 =>
  Sigma<&2, &2, XM.Bytes, xb13 =>
    K.P2({Nat.is_le(k3, 5n) == True{} : Bool},
    K.P2(XSt.Steps(k3, Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9)),
    K.P2({XE.Regs.rip(rs13) == Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(List.length(&2, Word(8n), DivSlow.p3.bs(is_rem, ctx, U32.sub(d, 2))))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs13, rsp, rbp),
    K.P2(BelowEq(xb2, xb13, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
         Iv.StackRel(rs13, xb13, rbp, ctx, Con{Sx.Wasm.Value.i64{vres}, rest}))))))>>>

def use_div_p3(-is_rem: Bool, -e: Mc.Env, -rs9: XE.Regs, -xb2: XM.Bytes, -bits9: List<&2, Bool>,
  -ctx: Ob.Ctx, -d: U32, -rsp: Word(64n), -rbp: Word(64n), -vres: Word(64n), -rest: List<&2, Sx.Wasm.Value>, -R: Data,
  res: DivSlowP3(is_rem, e, rs9, xb2, bits9, ctx, d, rsp, rbp, vres, rest),
  f: @+k3: Nat -> @+rs13: XE.Regs -> @+xb13: XM.Bytes ->
    ({Nat.is_le(k3, 5n) == True{} : Bool} ->
     XSt.Steps(k3, Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9)) ->
     {XE.Regs.rip(rs13) == Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(List.length(&2, Word(8n), DivSlow.p3.bs(is_rem, ctx, U32.sub(d, 2))))) : Word(64n)} ->
     Iv.PinnedRegs(rs13, rsp, rbp) ->
     BelowEq(xb2, xb13, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))) ->
     Iv.StackRel(rs13, xb13, rbp, ctx, Con{Sx.Wasm.Value.i64{vres}, rest}) -> R)) -> R:
  (+k3, (+rs13, (+xb13, (hk, (hst, (erip, (hp, (hbel, hstk)))))))) = res
  f(k3, rs13, xb13, hk, hst, erip, hp, hbel, hstk)

def step.div.slow.p3(+is_rem: Bool, +e: Mc.Env, +rs0: XE.Regs, +rs9: XE.Regs, +xb2: XM.Bytes, +bits9: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n), +q: Word(64n), +r: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp9: Iv.PinnedRegs(rs9, Word.sub(64n, rsp, H.W64(0, 16)), rbp),
  +h02_9: SlotRegsEx02(rs0, rs9), +e0_9: {XE.Regs.get(rs9, 0) == q : Word(64n)}, +e2_9: {XE.Regs.get(rs9, 2) == r : Word(64n)},
  +el_rsp2: {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 16))) == XE.Regs.get(rs0, 2) : Word(64n)},
  +el_rsp1: {St.Bytes.load64(xb2, Word.sub(64n, rsp, H.W64(0, 8))) == XE.Regs.get(rs0, 0) : Word(64n)},
  +hrest_xb2: Iv.StackRel(rs0, xb2, rbp, ctx, rest),
  +cs2: St.CodeSame(xb2, Mc.Env.m0(e)),
  +hc_3: Mc.CodeSpan(DivSlow.p3.bs(is_rem, ctx, U32.sub(d, 2)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs9))) ->
  DivSlowP3(is_rem, e, rs9, xb2, bits9, ctx, d, rsp, rbp, Bool.pick(Word(64n), is_rem, r, q), rest):
  (_, (+hhi, (+hle, +ersp))) = hfs
  +vres = Bool.pick(Word(64n), is_rem, r, q)
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +s1 = u32.sub1.nat(d, 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len)
  +hbd = p2.snd({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool},
    p2.snd({U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32}, {U32.is_lt(b, d) == True{} : Bool}), s1))
  +s2 = u32.sub2.nat(d, List.length(&2, Sx.Wasm.Value, rest), hd_len)
  +ea_nat = p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)
  +ef_a = p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
    p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2))
  +had = u32.lt_trans(a, b, d,
    p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool},
      p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, b) == True{} : Bool}), s2)),
    hbd)
  +rsp_hi: {U32.is_ge(St.Hi(rsp), 28673) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; slot_addr.hi_ge(rbp, Ob.Frame.slots(ctx), hhi))
  +rsp_le: {XW.U64.le_u(rsp, XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool};
     Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), rbp, XEl.Stack.rsp(), slot_addr.le_rbp(rbp, Ob.Frame.slots(ctx), hhi), hle))
  +rsp1 = Word.sub(64n, rsp, H.W64(0, 8))
  +rsp2 = Word.sub(64n, rsp, H.W64(0, 16))
  +hr1 = p2.fst(Iv.StackRange(rsp1), {XW.U64.le_u(rsp1, rsp) == True{} : Bool}, sub_small.stack_range(rsp, 8, rsp_hi, rsp_le))
  +hr2 = p2.fst(Iv.StackRange(rsp2), {XW.U64.le_u(rsp2, rsp) == True{} : Bool}, sub_small.stack_range(rsp, 16, rsp_hi, rsp_le))
  +e_add2: {Word.add(64n, rsp2, H.W64(0, 8)) == rsp1 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, rsp2, H.W64(0, 8)), Word.add(64n, Word.sub(64n, rsp1, H.W64(0, 8)), H.W64(0, 8)), rsp1,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rsp2, Word.sub(64n, rsp1, H.W64(0, 8)),
        Equal.sym(Word(64n), Word.sub(64n, rsp1, H.W64(0, 8)), rsp2, sub8.sub8(rsp))),
      N.sub.add(64n, rsp1, H.W64(0, 8), True{}))
  +e_add1: {Word.add(64n, rsp1, H.W64(0, 8)) == rsp : Word(64n)} = N.sub.add(64n, rsp, H.W64(0, 8), True{})
  +bs_sel = DivSlow.sel(is_rem)
  +bs_o2 = Xe.pure.bs(o => Ob.X.pop(2, o), Xe.pure.pop(2))
  +bs_o0 = Xe.pure.bs(o => Ob.X.pop(0, o), Xe.pure.pop(0))
  +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
  +bs_3 = DivSlow.p3.bs(is_rem, ctx, a)
  +l_st = List.length(&2, Word(8n), bs_st)
  +l_3 = List.length(&2, Word(8n), bs_3)
  +rip10 = XE.Regs.rip(rs9)
  +rip11 = Word.add(64n, rip10, XW.U64.from_nat(3n))
  +rip12 = Word.add(64n, rip11, XW.U64.from_nat(1n))
  +rip13 = Word.add(64n, rip12, XW.U64.from_nat(1n))
  +el_3: {l_3 == Nat.add(3n, Nat.add(1n, Nat.add(1n, l_st))) : Nat} =
    Equal.trans(Nat, l_3, Nat.add(List.length(&2, Word(8n), bs_sel), List.length(&2, Word(8n), K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)))),
      Nat.add(3n, Nat.add(1n, Nat.add(1n, l_st))),
      list.len.kapp(Word(8n), bs_sel, K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st))),
      (%Equal.sym(Nat, List.length(&2, Word(8n), bs_sel), 3n, div_sel.len(is_rem)) :
         {Nat.add(_, List.length(&2, Word(8n), K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)))) == Nat.add(3n, Nat.add(1n, Nat.add(1n, l_st))) : Nat};
       Equal.cong(Nat, Nat, z => Nat.add(3n, z), List.length(&2, Word(8n), K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st))), Nat.add(1n, Nat.add(1n, l_st)),
         Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st))),
           Nat.add(1n, List.length(&2, Word(8n), K.app(Word(8n), bs_o0, bs_st))), Nat.add(1n, Nat.add(1n, l_st)),
           list.len.kapp(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)),
           Equal.cong(Nat, Nat, z => Nat.add(1n, z), List.length(&2, Word(8n), K.app(Word(8n), bs_o0, bs_st)), Nat.add(1n, l_st), list.len.kapp(Word(8n), bs_o0, bs_st))))))
  +sp3a = Mc.code_span.split_k(bs_sel, K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip10, hc_3)
  +hc_sel = p2.fst(Mc.CodeSpan(bs_sel, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip10),
    Mc.CodeSpan(K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip10, XW.U64.from_nat(List.length(&2, Word(8n), bs_sel)))), sp3a)
  +hc_3b: Mc.CodeSpan(K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip11) =
    (%div_sel.len(is_rem) : Mc.CodeSpan(K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip10, XW.U64.from_nat(_)));
     p2.snd(Mc.CodeSpan(bs_sel, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip10),
       Mc.CodeSpan(K.app(Word(8n), bs_o2, K.app(Word(8n), bs_o0, bs_st)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip10, XW.U64.from_nat(List.length(&2, Word(8n), bs_sel)))), sp3a))
  +sp3b = Mc.code_span.split_k(bs_o2, K.app(Word(8n), bs_o0, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip11, hc_3b)
  +hc_o2 = p2.fst(Mc.CodeSpan(bs_o2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip11), Mc.CodeSpan(K.app(Word(8n), bs_o0, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), sp3b)
  +hc_3c = p2.snd(Mc.CodeSpan(bs_o2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip11), Mc.CodeSpan(K.app(Word(8n), bs_o0, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), sp3b)
  +sp3c = Mc.code_span.split_k(bs_o0, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12, hc_3c)
  +hc_o0 = p2.fst(Mc.CodeSpan(bs_o0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip13), sp3c)
  +hc_st = p2.snd(Mc.CodeSpan(bs_o0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip13), sp3c)
  use_div_sel(is_rem, e, rs0, rs9, xb2, bits9, rsp2, rbp, q, r, DivSlowP3(is_rem, e, rs9, xb2, bits9, ctx, d, rsp, rbp, vres, rest),
    step.div.slow.nz.sel(is_rem, e, rs0, rs9, xb2, bits9, rsp2, rbp, q, r, hp9, h02_9, e0_9, e2_9, cs2, hc_sel),
    +rs10 => hst10 => +erip10 => +hp10 => h02_10 => hres10 =>
      # pop rdx
      +ersp10 = p2.fst({XE.Regs.get(rs10, 4) == rsp2 : Word(64n)}, K.P2({XE.Regs.get(rs10, 5) == rbp : Word(64n)}, K.P2({XE.Regs.get(rs10, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs10, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs10, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs10, 15) == St.Data.va() : Word(64n)})))), hp10)
      +hcan11: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs10, 4), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs10, 4), rsp2, ersp10) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         vmas.can.stack(e, rsp2, 8, True{}, False{}, hr2, {==}))
      +hst11 = Mc.step.pop(e, rs10, xb2, bits9, 2, {==}, hcan11, cs2,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs10), rip11, erip10) : Mc.CodeSpan(bs_o2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_o2))
      +rip12_raw = Word.add(64n, XE.Regs.rip(rs10), XW.U64.from_nat(1n))
      +rs11_4 = XE.Regs.set(XE.Regs.set_rip(rs10, rip12_raw), 4, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)))
      +rs11 = XE.Regs.set(rs11_4, 2, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)))
      +ea11: {Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)) == rsp1 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs10, 4), H.W64(0, 8)), Word.add(64n, rsp2, H.W64(0, 8)), rsp1,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), XE.Regs.get(rs10, 4), rsp2, ersp10), e_add2)
      +erip11: {XE.Regs.rip(rs11) == rip12 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs11), rip12_raw, rip12,
          Equal.trans(Word(64n), XE.Regs.rip(rs11), XE.Regs.rip(rs11_4), rip12_raw, St.regs.rip.set(rs11_4, 2, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)), {==}),
            Equal.trans(Word(64n), XE.Regs.rip(rs11_4), XE.Regs.rip(XE.Regs.set_rip(rs10, rip12_raw)), rip12_raw,
              St.regs.rip.set(XE.Regs.set_rip(rs10, rip12_raw), 4, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)), {==}), Mc.regs.rip.set_rip(rs10, rip12_raw))),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs10), rip11, erip10))
      +hp11: Iv.PinnedRegs(rs11, rsp1, rbp) =
        (%ea11 : Iv.PinnedRegs(rs11, _, rbp);
         Iv.pinned.set_reg_other(rs11_4, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)), rbp, 2, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)),
           pinned.set_rsp(XE.Regs.set_rip(rs10, rip12_raw), rsp2, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)), rbp, Iv.pinned.set_rip(rs10, rsp2, rbp, rip12_raw, hp10)),
           {==}, {==}, {==}, {==}, {==}, {==}, {==}))
      +h02_11 = slot_regs_ex02.set_other(rs0, rs11_4, 2, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)), {==}, {==}, {==}, {==}, {==}, {==}, {==},
        slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs10, rip12_raw), 4, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}, {==}, {==}, {==}, {==},
          slot_regs_ex02.set_rip(rs0, rs10, rip12_raw, h02_10)))
      +hres11: {XE.Regs.get(rs11, 3) == vres : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs11, 3), XE.Regs.get(rs11_4, 3), vres, St.regs.get.set.ne(rs11_4, 2, 3, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs11_4, 3), XE.Regs.get(XE.Regs.set_rip(rs10, rip12_raw), 3), vres, St.regs.get.set.ne(XE.Regs.set_rip(rs10, rip12_raw), 4, 3, Word.add(64n, XE.Regs.get(rs10, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}),
            Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs10, rip12_raw), 3), XE.Regs.get(rs10, 3), vres, St.regs.get.set_rip(rs10, 3, rip12_raw), hres10)))
      +e2_11: {XE.Regs.get(rs11, 2) == XE.Regs.get(rs0, 2) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs11, 2), St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)), XE.Regs.get(rs0, 2),
          St.regs.get.set.eq(rs11_4, 2, St.Bytes.load64(xb2, XE.Regs.get(rs10, 4)), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs10, 4), rsp2, ersp10) : {St.Bytes.load64(xb2, _) == XE.Regs.get(rs0, 2) : Word(64n)}; el_rsp2))
      # pop rax
      +ersp11 = p2.fst({XE.Regs.get(rs11, 4) == rsp1 : Word(64n)}, K.P2({XE.Regs.get(rs11, 5) == rbp : Word(64n)}, K.P2({XE.Regs.get(rs11, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs11, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs11, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs11, 15) == St.Data.va() : Word(64n)})))), hp11)
      +hcan12: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs11, 4), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs11, 4), rsp1, ersp11) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         vmas.can.stack(e, rsp1, 8, True{}, False{}, hr1, {==}))
      +hst12 = Mc.step.pop(e, rs11, xb2, bits9, 0, {==}, hcan12, cs2,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs11), rip12, erip11) : Mc.CodeSpan(bs_o0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_o0))
      +rip13_raw = Word.add(64n, XE.Regs.rip(rs11), XW.U64.from_nat(1n))
      +rs12_4 = XE.Regs.set(XE.Regs.set_rip(rs11, rip13_raw), 4, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)))
      +rs12 = XE.Regs.set(rs12_4, 0, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)))
      +ea12: {Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)) == rsp : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs11, 4), H.W64(0, 8)), Word.add(64n, rsp1, H.W64(0, 8)), rsp,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), XE.Regs.get(rs11, 4), rsp1, ersp11), e_add1)
      +erip12: {XE.Regs.rip(rs12) == rip13 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs12), rip13_raw, rip13,
          Equal.trans(Word(64n), XE.Regs.rip(rs12), XE.Regs.rip(rs12_4), rip13_raw, St.regs.rip.set(rs12_4, 0, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), {==}),
            Equal.trans(Word(64n), XE.Regs.rip(rs12_4), XE.Regs.rip(XE.Regs.set_rip(rs11, rip13_raw)), rip13_raw,
              St.regs.rip.set(XE.Regs.set_rip(rs11, rip13_raw), 4, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), {==}), Mc.regs.rip.set_rip(rs11, rip13_raw))),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs11), rip12, erip11))
      +hp12: Iv.PinnedRegs(rs12, rsp, rbp) =
        (%ea12 : Iv.PinnedRegs(rs12, _, rbp);
         Iv.pinned.set_reg_other(rs12_4, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), rbp, 0, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)),
           pinned.set_rsp(XE.Regs.set_rip(rs11, rip13_raw), rsp1, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), rbp, Iv.pinned.set_rip(rs11, rsp1, rbp, rip13_raw, hp11)),
           {==}, {==}, {==}, {==}, {==}, {==}, {==}))
      +h02_12 = slot_regs_ex02.set_other(rs0, rs12_4, 0, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), {==}, {==}, {==}, {==}, {==}, {==}, {==},
        slot_regs_ex02.set_other(rs0, XE.Regs.set_rip(rs11, rip13_raw), 4, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}, {==}, {==}, {==}, {==},
          slot_regs_ex02.set_rip(rs0, rs11, rip13_raw, h02_11)))
      +e0_12: {XE.Regs.get(rs12, 0) == XE.Regs.get(rs0, 0) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs12, 0), St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), XE.Regs.get(rs0, 0),
          St.regs.get.set.eq(rs12_4, 0, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs11, 4), rsp1, ersp11) : {St.Bytes.load64(xb2, _) == XE.Regs.get(rs0, 0) : Word(64n)}; el_rsp1))
      +e2_12: {XE.Regs.get(rs12, 2) == XE.Regs.get(rs0, 2) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs12, 2), XE.Regs.get(rs12_4, 2), XE.Regs.get(rs0, 2), St.regs.get.set.ne(rs12_4, 0, 2, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs12_4, 2), XE.Regs.get(XE.Regs.set_rip(rs11, rip13_raw), 2), XE.Regs.get(rs0, 2), St.regs.get.set.ne(XE.Regs.set_rip(rs11, rip13_raw), 4, 2, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}),
            Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs11, rip13_raw), 2), XE.Regs.get(rs11, 2), XE.Regs.get(rs0, 2), St.regs.get.set_rip(rs11, 2, rip13_raw), e2_11)))
      +hslots12 = slot_regs_eq.restore02(rs0, rs12, h02_12, e0_12, e2_12)
      +hres12: {XE.Regs.get(rs12, 3) == vres : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs12, 3), XE.Regs.get(rs12_4, 3), vres, St.regs.get.set.ne(rs12_4, 0, 3, St.Bytes.load64(xb2, XE.Regs.get(rs11, 4)), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs12_4, 3), XE.Regs.get(XE.Regs.set_rip(rs11, rip13_raw), 3), vres, St.regs.get.set.ne(XE.Regs.set_rip(rs11, rip13_raw), 4, 3, Word.add(64n, XE.Regs.get(rs11, 4), XW.U64.from_nat(8n)), {==}, {==}, {==}),
            Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs11, rip13_raw), 3), XE.Regs.get(rs11, 3), vres, St.regs.get.set_rip(rs11, 3, rip13_raw), hres11)))
      # store_slot(a, rbx)
      use_store(e, rs12, xb2, bits9, ctx, a, 3, rsp, rbp, rest, Sx.Wasm.Value.i64{vres},
        DivSlowP3(is_rem, e, rs9, xb2, bits9, ctx, d, rsp, rbp, vres, rest),
        step.store_slot(e, rs12, xb2, bits9, ctx, a, 3, rsp, rbp, rest, Sx.Wasm.Value.i64{vres}, {==}, ef_a,
          (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
          hres12, hfs, spills_fit.slot(ctx, d, a, had, hsf), hp12,
          stack_rel.of_regs(rs0, rs12, xb2, rbp, ctx, rest, hslots12, hrest_xb2),
          cs2, (%Equal.sym(Word(64n), XE.Regs.rip(rs12), rip13, erip12) : Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_st)),
        +k13 => +rs13 => +xb13 => hk13 => hst13 => herip13_raw => hp13 => hbel13 => hstk13 =>
          (Nat.add(3n, k13), (rs13, (xb13,
            (nat.le.add(3n, 3n, k13, 2n, {==}, hk13),
            (XSt.steps.trans(1n, Nat.add(2n, k13), Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs10, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9), hst10,
               XSt.steps.trans(1n, Nat.add(1n, k13), Mc.StateOf(e, rs10, xb2, bits9), Mc.StateOf(e, rs11, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9), hst11,
                 XSt.steps.trans(1n, k13, Mc.StateOf(e, rs11, xb2, bits9), Mc.StateOf(e, rs12, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9), hst12, hst13))),
            (Equal.trans(Word(64n), XE.Regs.rip(rs13), Word.add(64n, rip13, XW.U64.from_nat(l_st)), Word.add(64n, rip10, XW.U64.from_nat(l_3)),
               Equal.trans(Word(64n), XE.Regs.rip(rs13), Word.add(64n, XE.Regs.rip(rs12), XW.U64.from_nat(l_st)), Word.add(64n, rip13, XW.U64.from_nat(l_st)),
                 herip13_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_st)), XE.Regs.rip(rs12), rip13, erip12)),
               Equal.trans(Word(64n), Word.add(64n, rip13, XW.U64.from_nat(l_st)), Word.add(64n, rip12, XW.U64.from_nat(Nat.add(1n, l_st))), Word.add(64n, rip10, XW.U64.from_nat(l_3)),
                 Mc.add.rip.assoc(rip12, 1n, l_st),
                 Equal.trans(Word(64n), Word.add(64n, rip12, XW.U64.from_nat(Nat.add(1n, l_st))), Word.add(64n, rip11, XW.U64.from_nat(Nat.add(1n, Nat.add(1n, l_st)))), Word.add(64n, rip10, XW.U64.from_nat(l_3)),
                   Mc.add.rip.assoc(rip11, 1n, Nat.add(1n, l_st)),
                   (%Equal.sym(Nat, l_3, Nat.add(3n, Nat.add(1n, Nat.add(1n, l_st))), el_3) : {Word.add(64n, rip11, XW.U64.from_nat(Nat.add(1n, Nat.add(1n, l_st)))) == Word.add(64n, rip10, XW.U64.from_nat(_)) : Word(64n)};
                    Mc.add.rip.assoc(rip10, 3n, Nat.add(1n, Nat.add(1n, l_st))))))),
            (hp13, (hbel13, hstk13))))))))))

def step.div.slow.nz(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +q: Word(64n), +r: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool},
  +eq: {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == q : Word(64n)},
  +er: {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == r : Word(64n)},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o),
                               Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))),
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o),
               Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))),
    Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, rest}):
  +vres = Bool.pick(Word(64n), is_rem, r, q)
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  +bs_all = Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o), Xe.pure.div.slow(is_rem, ctx, a, b))
  +bs_1 = DivSlow.p1.bs(ctx, a, b)
  +bs_3 = DivSlow.p3.bs(is_rem, ctx, a)
  +l_1 = List.length(&2, Word(8n), bs_1)
  +l_3 = List.length(&2, Word(8n), bs_3)
  +l_all = List.length(&2, Word(8n), bs_all)
  +el_all: {l_all == Nat.add(l_1, Nat.add(15n, l_3)) : Nat} =
    Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_1, K.app(Word(8n), DivSlow.mid(), bs_3))), Nat.add(l_1, Nat.add(15n, l_3)),
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_1, K.app(Word(8n), DivSlow.mid(), bs_3)), pure.div.slow.bs(is_rem, ctx, a, b)),
      Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_1, K.app(Word(8n), DivSlow.mid(), bs_3))),
        Nat.add(l_1, List.length(&2, Word(8n), K.app(Word(8n), DivSlow.mid(), bs_3))), Nat.add(l_1, Nat.add(15n, l_3)),
        list.len.kapp(Word(8n), bs_1, K.app(Word(8n), DivSlow.mid(), bs_3)),
        Equal.cong(Nat, Nat, z => Nat.add(l_1, z), List.length(&2, Word(8n), K.app(Word(8n), DivSlow.mid(), bs_3)), Nat.add(15n, l_3), list.len.kapp(Word(8n), DivSlow.mid(), bs_3))))
  +rip0 = XE.Regs.rip(rs)
  +rip4 = Word.add(64n, rip0, XW.U64.from_nat(l_1))
  +rip10 = Word.add(64n, rip4, XW.U64.from_nat(15n))
  +sp_top = code_span.app(bs_all, bs_1, K.app(Word(8n), DivSlow.mid(), bs_3), pure.div.slow.bs(is_rem, ctx, a, b), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc_1 = p2.fst(Mc.CodeSpan(bs_1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), DivSlow.mid(), bs_3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp_top)
  +hc_23 = p2.snd(Mc.CodeSpan(bs_1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan(K.app(Word(8n), DivSlow.mid(), bs_3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp_top)
  +sp_23 = Mc.code_span.split_k(DivSlow.mid(), bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_23)
  +hc_mid = p2.fst(Mc.CodeSpan(DivSlow.mid(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
    Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip10), sp_23)
  +hc_3 = p2.snd(Mc.CodeSpan(DivSlow.mid(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
    Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip10), sp_23)
  +rsp2 = Word.sub(64n, rsp, H.W64(0, 16))
  use_div_p1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{Sx.Wasm.Value.i64{vres}, rest}),
    step.div.slow.p1(e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, hd_len, hfs, hsf, hp, hstk, cs, hc_1),
    +k1 => +rs4 => +xb2 => _ => hk1 => hst1 => +erip4 => hp4 => h02_4 => hr11_4 => hr3_4 => +cs2 => hbel2 => el2 => el1 => hrest_xb2 =>
      use_div_p2(e, rs, rs4, xb2, bits, rsp2, rbp, q, r, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{Sx.Wasm.Value.i64{vres}, rest}),
        step.div.slow.p2(e, rs, rs4, xb2, bits, rsp2, rbp, wa, wb, q, r, hnz, eq, er, hp4, h02_4, hr11_4, hr3_4, cs2,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(DivSlow.mid(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_mid)),
        +rs9 => +bits9 => hst2 => +erip9_raw => hp9 => h02_9 => e0_9 => e2_9 =>
          +erip9: {XE.Regs.rip(rs9) == rip10 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs9), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(15n)), rip10,
              erip9_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(15n)), XE.Regs.rip(rs4), rip4, erip4))
          use_div_p3(is_rem, e, rs9, xb2, bits9, ctx, d, rsp, rbp, vres, rest, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{Sx.Wasm.Value.i64{vres}, rest}),
            step.div.slow.p3(is_rem, e, rs, rs9, xb2, bits9, ctx, d, rsp, rbp, q, r, rest, hd_len, hfs, hsf, hp9, h02_9, e0_9, e2_9, el2, el1, hrest_xb2, cs2,
              (%Equal.sym(Word(64n), XE.Regs.rip(rs9), rip10, erip9) : Mc.CodeSpan(bs_3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_3)),
            +k3 => +rs13 => +xb13 => hk3 => hst3 => erip13_raw => hp13 => hbel13 => hstk13 =>
              +k_tot = Nat.add(k1, Nat.add(5n, k3))
              (k_tot, (rs13, (xb13, (bits9,
                (nat.ge1.add_r(k1, Nat.add(5n, k3), nat.ge1.add_l(5n, k3, {==})),
                 (K.le.trans(k_tot, 16n, 24n, nat.le.add(k1, 6n, Nat.add(5n, k3), 10n, hk1, nat.le.add(5n, 5n, k3, 5n, {==}, hk3)), {==}),
                  (XSt.steps.trans(k1, Nat.add(5n, k3), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs13, xb13, bits9), hst1,
                     XSt.steps.trans(5n, k3, Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs9, xb2, bits9), Mc.StateOf(e, rs13, xb13, bits9), hst2, hst3)),
                   (Equal.trans(Word(64n), XE.Regs.rip(rs13), Word.add(64n, rip10, XW.U64.from_nat(l_3)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                      Equal.trans(Word(64n), XE.Regs.rip(rs13), Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(l_3)), Word.add(64n, rip10, XW.U64.from_nat(l_3)),
                        erip13_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_3)), XE.Regs.rip(rs9), rip10, erip9)),
                      Equal.trans(Word(64n), Word.add(64n, rip10, XW.U64.from_nat(l_3)), Word.add(64n, rip4, XW.U64.from_nat(Nat.add(15n, l_3))), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                        Mc.add.rip.assoc(rip4, 15n, l_3),
                        (%Equal.sym(Nat, l_all, Nat.add(l_1, Nat.add(15n, l_3)), el_all) : {Word.add(64n, rip4, XW.U64.from_nat(Nat.add(15n, l_3))) == Word.add(64n, rip0, XW.U64.from_nat(_)) : Word(64n)};
                         Mc.add.rip.assoc(rip0, l_1, Nat.add(15n, l_3))))),
                    (hp13, (below.trans(xbytes, xb2, xb13, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx))), hbel2, hbel13), hstk13)))))))))))))

def step.emit.div.zero.go(eq2: Bool, +is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +heq2: {U32.is_eq(d, 2) == eq2 : Bool},
  +hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpTrap(e, rs, xbytes, bits):
  match eq2:
    case True{}:
      +ernil = list.len0.nil(Sx.Wasm.Value, rest, u32.eq2.len0(d, List.length(&2, Sx.Wasm.Value, rest), hd_len, heq2))
      +hstk_n: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, Nil{}}}) =
        (%ernil : Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, _}}); hstk)
      +evb = p2.fst({XE.Regs.get(rs, 1) == wb : Word(64n)}, K.P2({XE.Regs.get(rs, 0) == wa : Word(64n)}, Unit), hstk_n)
      step.div.fast.zero(is_rem, e, rs, xbytes, bits, wb, evb, hz, cs,
        (%pure.div.t(is_rem, ctx, d, heq2) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
    case False{}:
      step.div.slow.zero(is_rem, e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, hz, hd_len, hfs, hsf, hp, hstk, cs,
        (%pure.div.f(is_rem, ctx, d, heq2) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.emit.div.zero(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hz: {Sd.Word.is_zero(64n, wb) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpTrap(e, rs, xbytes, bits):
  step.emit.div.zero.go(U32.is_eq(d, 2), is_rem, e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, rest, {==}, hz, hd_len, hfs, hsf, hp, hstk, cs, hc)

def use_op_ok(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -rsp: Word(64n), -rbp: Word(64n), -ctx: Ob.Ctx, -bs1: Bs(), -bs2: Bs(), -stk1: List<&2, Sx.Wasm.Value>, -stk2: List<&2, Sx.Wasm.Value>,
  ebs: {bs1 == bs2 : Bs()}, estk: {stk1 == stk2 : List<&2, Sx.Wasm.Value>},
  h: OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs1, stk1)) -> OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs2, stk2):
  %ebs : OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, stk2)
  %estk : OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs1, _)
  h

def step.emit.div.nz.go(eq2: Bool, +is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +q: Word(64n), +r: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +heq2: {U32.is_eq(d, 2) == eq2 : Bool},
  +hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool},
  +eq: {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == q : Word(64n)},
  +er: {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == r : Word(64n)},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
    Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, rest}):
  match eq2:
    case True{}:
      +vres = Bool.pick(Word(64n), is_rem, r, q)
      +ernil = list.len0.nil(Sx.Wasm.Value, rest, u32.eq2.len0(d, List.length(&2, Sx.Wasm.Value, rest), hd_len, heq2))
      +hstk_n: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, Nil{}}}) =
        (%ernil : Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, _}}); hstk)
      +evb = p2.fst({XE.Regs.get(rs, 1) == wb : Word(64n)}, K.P2({XE.Regs.get(rs, 0) == wa : Word(64n)}, Unit), hstk_n)
      +eva = p2.fst({XE.Regs.get(rs, 0) == wa : Word(64n)}, Unit, p2.snd({XE.Regs.get(rs, 1) == wb : Word(64n)}, K.P2({XE.Regs.get(rs, 0) == wa : Word(64n)}, Unit), hstk_n))
      +ebs = pure.div.t(is_rem, ctx, d, heq2)
      use_op_ok(e, rs, xbytes, bits, rsp, rbp, ctx,
        Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)),
        Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
        Con{Sx.Wasm.Value.i64{vres}, Nil{}}, Con{Sx.Wasm.Value.i64{vres}, rest},
        Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
          Xe.pure.bs(o => Ob.Emit.div.fast(is_rem, o), Xe.pure.div.fast(is_rem)), ebs),
        Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, z => Con{Sx.Wasm.Value.i64{vres}, z}, Nil{}, rest,
          Equal.sym(List<&2, Sx.Wasm.Value>, rest, Nil{}, ernil)),
        step.div.fast.nz(is_rem, e, rs, xbytes, bits, ctx, rsp, rbp, wa, wb, q, r, eva, evb, hnz, eq, er, hp, cs,
          (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)))
    case False{}:
      +vres = Bool.pick(Word(64n), is_rem, r, q)
      +ebs = pure.div.f(is_rem, ctx, d, heq2)
      use_op_ok(e, rs, xbytes, bits, rsp, rbp, ctx,
        Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o), Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))),
        Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
        Con{Sx.Wasm.Value.i64{vres}, rest}, Con{Sx.Wasm.Value.i64{vres}, rest},
        Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
          Xe.pure.bs(o => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o), Xe.pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1))), ebs),
        {==},
        step.div.slow.nz(is_rem, e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, q, r, rest, hnz, eq, er, hd_len, hfs, hsf, hp, hstk, cs,
          (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)))

def step.emit.div.nz(+is_rem: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +wb: Word(64n), +q: Word(64n), +r: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hnz: {Sd.Word.is_zero(64n, wb) == False{} : Bool},
  +eq: {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == q : Word(64n)},
  +er: {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, wa, wb)) == r : Word(64n)},
  +hd_len: {U32.to_nat(d) == 2n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wb}, Con{Sx.Wasm.Value.i64{wa}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.div(is_rem, ctx, d, o), Xe.pure.div(is_rem, ctx, d)),
    Con{Sx.Wasm.Value.i64{Bool.pick(Word(64n), is_rem, r, q)}, rest}):
  step.emit.div.nz.go(U32.is_eq(d, 2), is_rem, e, rs, xbytes, bits, ctx, d, rsp, rbp, wa, wb, q, r, rest, {==}, hnz, eq, er, hd_len, hfs, hsf, hp, hstk, cs, hc)

# 4.7 Section 4D: Select, unary opcodes, unreachable, return
# ----------------------------------------------------------

def u32.is_zero.word(w: Word(32n)) -> {U32.is_zero(U32{w}) == Sd.Word.is_zero(32n, w) : Bool}:
  {==}

def slot_regs_ex.of_eq(+rs0: XE.Regs, +rs1: XE.Regs, +dst: U32, +heq: SlotRegsEx(rs0, rs1, 3)) -> SlotRegsEx(rs0, rs1, dst):
  (slot_eq_at.of.if(U32.is_eq(0, dst), rs0, rs1, dst, 0, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 0, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(1, dst), rs0, rs1, dst, 1, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 1, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(2, dst), rs0, rs1, dst, 2, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 2, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(6, dst), rs0, rs1, dst, 3, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 3, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(7, dst), rs0, rs1, dst, 4, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 4, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(8, dst), rs0, rs1, dst, 5, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 5, {==}, {==}, heq)),
  (slot_eq_at.of.if(U32.is_eq(9, dst), rs0, rs1, dst, 6, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 6, {==}, {==}, heq)),
   slot_eq_at.of.if(U32.is_eq(10, dst), rs0, rs1, dst, 7, {==}, _ => slot_regs_ex.get(rs0, rs1, 3, 7, {==}, {==}, heq)))))))))

def val64.pick(b: Bool, +vy: Sx.Wasm.Value, +vx: Sx.Wasm.Value) ->
  {Bool.pick(Word(64n), b, St.Val64(vy), St.Val64(vx)) == St.Val64(Bool.pick(Sx.Wasm.Value, b, vy, vx)) : Word(64n)}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cmove.props(take: Bool, +rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +src: U32,
  +ht: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == take : Bool},
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp)) ->
  K.P2({XE.Regs.rip(Mc.Cmove.regs(rs, dst, src)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)) : Word(64n)},
  K.P2(Iv.PinnedRegs(Mc.Cmove.regs(rs, dst, src), rsp, rbp),
  K.P2({XE.Regs.get(Mc.Cmove.regs(rs, dst, src), dst) == Bool.pick(Word(64n), take, XE.Regs.get(rs, src), XE.Regs.get(rs, dst)) : Word(64n)},
       SlotRegsEx(rs, Mc.Cmove.regs(rs, dst, src), dst)))):
  match take:
    case True{}:
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{}, ht) :
        K.P2({XE.Regs.rip(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1)) == rip1 : Word(64n)},
        K.P2(Iv.PinnedRegs(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), rsp, rbp),
        K.P2({XE.Regs.get(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), dst) == XE.Regs.get(rs, src) : Word(64n)},
             SlotRegsEx(rs, Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), dst))))
      (Equal.trans(Word(64n), XE.Regs.rip(XE.Regs.set(rs1, dst, XE.Regs.get(rs, src))), XE.Regs.rip(rs1), rip1,
         St.regs.rip.set(rs1, dst, XE.Regs.get(rs, src), hd), Mc.regs.rip.set_rip(rs, rip1)),
      (Iv.pinned.set_reg_other(rs1, rsp, rbp, dst, XE.Regs.get(rs, src), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), hd, hne4, hne5, hne12, hne13, hne14, hne15),
      (St.regs.get.set.eq(rs1, dst, XE.Regs.get(rs, src), hd),
       slot_regs_ex.of_set(rs, rs1, dst, XE.Regs.get(rs, src), hd, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs))))))
    case False{}:
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{}, ht) :
        K.P2({XE.Regs.rip(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1)) == rip1 : Word(64n)},
        K.P2(Iv.PinnedRegs(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), rsp, rbp),
        K.P2({XE.Regs.get(Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), dst) == XE.Regs.get(rs, dst) : Word(64n)},
             SlotRegsEx(rs, Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), dst))))
      (Mc.regs.rip.set_rip(rs, rip1),
      (Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp),
      (St.regs.get.set_rip(rs, dst, rip1),
       slot_regs_ex.of_eq(rs, rs1, dst, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs))))))

def pure.bs.then2_nested(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, p1: Xe.Pure(f1), p2: Xe.Pure(f2)) ->
  {Xe.pure.bs(o => f2(f1(o)), Xe.pure.then(f1, f2, p1, p2)) == K.app(Word(8n), Xe.pure.bs(f1, p1), Xe.pure.bs(f2, p2)) : Bs()}:
  (+bs1, _) = p1
  (+bs2, _) = p2
  {==}

def pure.select.t(+ctx: Ob.Ctx, +d: U32, hlt: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)), o), Xe.pure.rr32(133, Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)))),
                   Xe.pure.bs(o => Ob.X.cmove(Ob.Slot.reg(U32.sub(d, 3)), Ob.Slot.reg(U32.sub(d, 2)), o), Xe.pure.cmove(Ob.Slot.reg(U32.sub(d, 3)), Ob.Slot.reg(U32.sub(d, 2))))) : Bs()}:
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  -f1: Ob.Out -> Ob.Out = o => Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), o)
  -fa: Ob.Out -> Ob.Out = o => f2(f1(o))
  -pa: Xe.Pure(fa) = Xe.pure.then(f1, f2, Xe.pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c)), Xe.pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y)))
  -fb: Ob.Out -> Ob.Out = o1 => Ob.Store.slot(ctx, x, 3, Ob.X.cmove(3, 11, Ob.Load.slot(ctx, x, 3, Ob.Load.slot(ctx, y, 11, Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, c, 11, o1))))))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(o => Ob.Load.slot(ctx, c, 11, o), o => Ob.Store.slot(ctx, x, 3, Ob.X.cmove(3, 11, Ob.Load.slot(ctx, x, 3, Ob.Load.slot(ctx, y, 11, Ob.X.rr32(133, 11, 11, o))))),
      Xe.pure.load_slot(ctx, c, 11),
      Xe.pure.then(o => Ob.X.rr32(133, 11, 11, o), o => Ob.Store.slot(ctx, x, 3, Ob.X.cmove(3, 11, Ob.Load.slot(ctx, x, 3, Ob.Load.slot(ctx, y, 11, o)))),
        Xe.pure.rr32(133, 11, 11),
        Xe.pure.then(o => Ob.Load.slot(ctx, y, 11, o), o => Ob.Store.slot(ctx, x, 3, Ob.X.cmove(3, 11, Ob.Load.slot(ctx, x, 3, o))),
          Xe.pure.load_slot(ctx, y, 11),
          Xe.pure.then(o => Ob.Load.slot(ctx, x, 3, o), o => Ob.Store.slot(ctx, x, 3, Ob.X.cmove(3, 11, o)),
            Xe.pure.load_slot(ctx, x, 3),
            Xe.pure.then(o => Ob.X.cmove(3, 11, o), o => Ob.Store.slot(ctx, x, 3, o), Xe.pure.cmove(3, 11), Xe.pure.store_slot(ctx, x, 3))))))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)),
    Xe.pure.bs(fa, pa),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c))), Xe.pure.bs(f2, Xe.pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y)))),
    pure.if.t(U32.is_lt(c, 8), fa, fb, pa, pb, hlt),
    pure.bs.then2_nested(f1, f2, Xe.pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c)), Xe.pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y))))

def pure.select.f(+ctx: Ob.Ctx, +d: U32, hge: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, o), Xe.pure.rr32(133, 11, 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 3), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 3), 3)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.cmove(3, 11, o), Xe.pure.cmove(3, 11)),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 3), 3, o), Xe.pure.store_slot(ctx, U32.sub(d, 3), 3))))))) : Bs()}:
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  -f1: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, c, 11, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.rr32(133, 11, 11, o)
  -f3: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, y, 11, o)
  -f4: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, x, 3, o)
  -f5: Ob.Out -> Ob.Out = o => Ob.X.cmove(3, 11, o)
  -f6: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, x, 3, o)
  -fa: Ob.Out -> Ob.Out = o1 => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o1))
  -pa: Xe.Pure(fa) = Xe.pure.then(o => Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o), o => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), o),
    Xe.pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c)), Xe.pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y)))
  -fb: Ob.Out -> Ob.Out = o => f6(f5(f4(f3(f2(f1(o))))))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(f1, o => f6(f5(f4(f3(f2(o))))), Xe.pure.load_slot(ctx, c, 11),
      Xe.pure.then(f2, o => f6(f5(f4(f3(o)))), Xe.pure.rr32(133, 11, 11),
        Xe.pure.then(f3, o => f6(f5(f4(o))), Xe.pure.load_slot(ctx, y, 11),
          Xe.pure.then(f4, o => f6(f5(o)), Xe.pure.load_slot(ctx, x, 3),
            Xe.pure.then(f5, f6, Xe.pure.cmove(3, 11), Xe.pure.store_slot(ctx, x, 3))))))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)),
    Xe.pure.bs(fb, pb),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.load_slot(ctx, c, 11)),
    K.app(Word(8n), Xe.pure.bs(f2, Xe.pure.rr32(133, 11, 11)),
    K.app(Word(8n), Xe.pure.bs(f3, Xe.pure.load_slot(ctx, y, 11)),
    K.app(Word(8n), Xe.pure.bs(f4, Xe.pure.load_slot(ctx, x, 3)),
    K.app(Word(8n), Xe.pure.bs(f5, Xe.pure.cmove(3, 11)),
                    Xe.pure.bs(f6, Xe.pure.store_slot(ctx, x, 3))))))),
    pure.if.f(U32.is_lt(c, 8), fa, fb, pa, pb, hge),
    pure.bs.then6_nested(f1, f2, f3, f4, f5, f6,
      Xe.pure.load_slot(ctx, c, 11), Xe.pure.rr32(133, 11, 11), Xe.pure.load_slot(ctx, y, 11),
      Xe.pure.load_slot(ctx, x, 3), Xe.pure.cmove(3, 11), Xe.pure.store_slot(ctx, x, 3)))

def step.select.slow.p1(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +vx: Sx.Wasm.Value, +vy: Sx.Wasm.Value, +wc: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 3n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, rest}}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc_lc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_t: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, o), Xe.pure.rr32(133, 11, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)))))),
  +hc_ly: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11))))), XW.U64.from_nat(3n))),
  +hc_lx: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 3), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 3), 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11))))), XW.U64.from_nat(3n)),
      XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 11))))))) ->
  Sigma<&2, &2, Nat, k1 =>
  Sigma<&2, &2, XE.Regs, rs4 =>
    K.P2({Nat.is_le(k1, 7n) == True{} : Bool},
    K.P2(XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits)),
    K.P2({XE.Regs.rip(rs4) == Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, XE.Regs.rip(rs),
            XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11))))),
            XW.U64.from_nat(3n)),
            XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 2), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 2), 11))))),
            XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 3), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 3), 3))))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs4, rsp, rbp),
    K.P2(SlotRegsEx(rs, rs4, 3),
    K.P2({XE.Regs.get(rs4, 3) == St.Val64(vx) : Word(64n)},
    K.P2({XE.Regs.get(rs4, 11) == St.Val64(vy) : Word(64n)},
         {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4)) == U32.is_zero(U32{wc}) : Bool})))))))>>:
  (_, (+hhi, (+hle, _))) = hfs
  +n = List.length(&2, Sx.Wasm.Value, rest)
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  +s1 = u32.sub1.nat(d, 2n+n, hd_len)
  +ef_c = p2.fst({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool},
    p2.snd({U32.to_nat(c) == 2n+n : Nat}, K.P2({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool}), s1))
  +s2 = u32.sub2.nat(d, 1n+n, hd_len)
  +ef_y = p2.fst({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool},
    p2.snd({U32.to_nat(y) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool}), s2))
  +s3 = u32.sub3.nat(d, n, hd_len)
  +ef_x = p2.fst({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool},
    p2.snd({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3))
  +hvc0 = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(2n+n)) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vy, Con{vx, rest}}), hstk)
  +hstk_y = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(2n+n)) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vy, Con{vx, rest}}), hstk)
  +hvy0 = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(1n+n)) == St.Val64(vy) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vx, rest}), hstk_y)
  +hvx0 = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vx) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest),
    p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(1n+n)) == St.Val64(vy) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vx, rest}), hstk_y))
  +l_lc = List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, c, 11, o), Xe.pure.load_slot(ctx, c, 11)))
  +l_ly = List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, y, 11, o), Xe.pure.load_slot(ctx, y, 11)))
  +l_lx = List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, x, 3, o), Xe.pure.load_slot(ctx, x, 3)))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_lc))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(3n))
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(l_ly))
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(l_lx))
  +erbp0 = pinned.rbp(rs, rsp, rbp, hp)
  # Step 1: load_slot(c, 11)
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c))
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
      St.regs.rip.set(XE.Regs.set_rip(rs, rip1), 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c), {==}), Mc.regs.rip.set_rip(rs, rip1))
  +hp1 = pinned.set_scratch(XE.Regs.set_rip(rs, rip1), rsp, rbp, 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Inr{{==}})
  +hslots1 = slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c), {==}, {==}, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))
  +ec1: {XE.Regs.get(rs1, 11) == Sd.Word.pad(32n, 32n, wc) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 11), Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c), Sd.Word.pad(32n, 32n, wc),
      St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 11, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, c), {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {Iv.SlotVal(rs, xbytes, _, ctx, c) == Sd.Word.pad(32n, 32n, wc) : Word(64n)};
       %ef_c : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}; hvc0))
  # Step 2: test32 r11, r11
  +fl2 = XW.Flags.logic(32n, wc)
  +hev2: {XE.Alu.eval32(XS.AluOp.test{}, XE.Regs.get(rs1, 11), XE.Regs.get(rs1, 11)) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl2, False{}} : XE.AluRes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 11), Sd.Word.pad(32n, 32n, wc), ec1) : {XE.Alu.eval32(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl2, False{}} : XE.AluRes};
     %Equal.sym(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, wc)), wc, lo32.pad32(wc)) :
       {XE.Alu.eval32.go(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl2, False{}} : XE.AluRes};
     %Equal.sym(Word(32n), Word.and(32n, wc, wc), wc, word.and.self(32n, wc)) :
       {XE.AluRes{Sd.Word.pad(32n, 32n, wc), XW.Flags.logic(32n, _), False{}} == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl2, False{}} : XE.AluRes}; {==})
  +hst2 = step.alu32.f(e, rs1, xbytes, bits, 133, XS.AluOp.test{}, 11, 11, Sd.Word.pad(32n, 32n, wc), fl2, dec.op.test, {==}, hev2, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, o), Xe.pure.rr32(133, 11, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_t))
  +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
  +rs2 = XE.Regs.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl2)
  +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_raw, rip2,
      Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(XE.Regs.set_rip(rs1, rip2_raw)), rip2_raw, St.regs.rip.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl2), Mc.regs.rip.set_rip(rs1, rip2_raw)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1))
  +hp2 = pinned.set_flags(XE.Regs.set_rip(rs1, rip2_raw), rsp, rbp, fl2, Iv.pinned.set_rip(rs1, rsp, rbp, rip2_raw, hp1))
  +erbp2 = pinned.rbp(rs2, rsp, rbp, hp2)
  +hslots2 = slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs1, rip2_raw), fl2, slot_regs_eq.set_rip(rs, rs1, rip2_raw, hslots1))
  +efl2: {XE.Regs.flags(rs2) == fl2 : XW.Flags} = regs.flags.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl2)
  # Step 3: load_slot(y, 11)
  +rip3_raw = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_ly))
  +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y))
  +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_raw, rip3,
      Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(XE.Regs.set_rip(rs2, rip3_raw)), rip3_raw,
        St.regs.rip.set(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), {==}), Mc.regs.rip.set_rip(rs2, rip3_raw)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_ly)), XE.Regs.rip(rs2), rip2, erip2))
  +hp3 = pinned.set_scratch(XE.Regs.set_rip(rs2, rip3_raw), rsp, rbp, 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), Iv.pinned.set_rip(rs2, rsp, rbp, rip3_raw, hp2), Inr{{==}})
  +erbp3 = pinned.rbp(rs3, rsp, rbp, hp3)
  +hslots3 = slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), {==}, {==}, slot_regs_eq.set_rip(rs, rs2, rip3_raw, hslots2))
  +efl3: {XE.Regs.flags(rs3) == fl2 : XW.Flags} =
    Equal.trans(XW.Flags, XE.Regs.flags(rs3), XE.Regs.flags(XE.Regs.set_rip(rs2, rip3_raw)), fl2,
      St.regs.flags.set(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), {==}),
      Equal.trans(XW.Flags, XE.Regs.flags(XE.Regs.set_rip(rs2, rip3_raw)), XE.Regs.flags(rs2), fl2, St.regs.flags.set_rip(rs2, rip3_raw), efl2))
  +ey3: {XE.Regs.get(rs3, 11) == St.Val64(vy) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 11), Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), St.Val64(vy),
      St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3_raw), 11, Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, y), {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {Iv.SlotVal(rs2, xbytes, _, ctx, y) == St.Val64(vy) : Word(64n)};
       Equal.trans(Word(64n), Iv.SlotVal(rs2, xbytes, rbp, ctx, y), Iv.SlotVal(rs, xbytes, rbp, ctx, y), St.Val64(vy),
         slot_val.of_regs.if(U32.is_lt(y, 8), rs, rs2, xbytes, rbp, ctx, y, {==}, hslots2),
         (%ef_y : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vy) : Word(64n)}; hvy0))))
  # Step 4: load_slot(x, 3)
  +rip4_raw = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(l_lx))
  +rs4 = XE.Regs.set(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x))
  +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_raw, rip4,
      Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(XE.Regs.set_rip(rs3, rip4_raw)), rip4_raw,
        St.regs.rip.set(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), {==}), Mc.regs.rip.set_rip(rs3, rip4_raw)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_lx)), XE.Regs.rip(rs3), rip3, erip3))
  +efl4: {XE.Regs.flags(rs4) == fl2 : XW.Flags} =
    Equal.trans(XW.Flags, XE.Regs.flags(rs4), XE.Regs.flags(XE.Regs.set_rip(rs3, rip4_raw)), fl2,
      St.regs.flags.set(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), {==}),
      Equal.trans(XW.Flags, XE.Regs.flags(XE.Regs.set_rip(rs3, rip4_raw)), XE.Regs.flags(rs3), fl2, St.regs.flags.set_rip(rs3, rip4_raw), efl3))
  use_load(e, rs, xbytes, bits, ctx, c, 11,
    Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, XE.Regs, rs4_ =>
      K.P2({Nat.is_le(k1, 7n) == True{} : Bool}, K.P2(XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4_, xbytes, bits)),
      K.P2({XE.Regs.rip(rs4_) == rip4 : Word(64n)}, K.P2(Iv.PinnedRegs(rs4_, rsp, rbp), K.P2(SlotRegsEx(rs, rs4_, 3),
      K.P2({XE.Regs.get(rs4_, 3) == St.Val64(vx) : Word(64n)}, K.P2({XE.Regs.get(rs4_, 11) == St.Val64(vy) : Word(64n)},
           {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4_)) == U32.is_zero(U32{wc}) : Bool})))))))>>,
    step.load_slot(e, rs, xbytes, bits, ctx, c, 11, {==}, {==}, {==},
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
      cs, hc_lc),
    +k1 => hk1 => hst1 =>
      use_load(e, rs2, xbytes, bits, ctx, y, 11,
        Sigma<&2, &2, Nat, k1_ => Sigma<&2, &2, XE.Regs, rs4_ =>
          K.P2({Nat.is_le(k1_, 7n) == True{} : Bool}, K.P2(XSt.Steps(k1_, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4_, xbytes, bits)),
          K.P2({XE.Regs.rip(rs4_) == rip4 : Word(64n)}, K.P2(Iv.PinnedRegs(rs4_, rsp, rbp), K.P2(SlotRegsEx(rs, rs4_, 3),
          K.P2({XE.Regs.get(rs4_, 3) == St.Val64(vx) : Word(64n)}, K.P2({XE.Regs.get(rs4_, 11) == St.Val64(vy) : Word(64n)},
               {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4_)) == U32.is_zero(U32{wc}) : Bool})))))))>>,
        step.load_slot(e, rs2, xbytes, bits, ctx, y, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, y, 11, o), Xe.pure.load_slot(ctx, y, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_ly)),
        +k3 => hk3 => hst3 =>
          use_load(e, rs3, xbytes, bits, ctx, x, 3,
            Sigma<&2, &2, Nat, k1_ => Sigma<&2, &2, XE.Regs, rs4_ =>
              K.P2({Nat.is_le(k1_, 7n) == True{} : Bool}, K.P2(XSt.Steps(k1_, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4_, xbytes, bits)),
              K.P2({XE.Regs.rip(rs4_) == rip4 : Word(64n)}, K.P2(Iv.PinnedRegs(rs4_, rsp, rbp), K.P2(SlotRegsEx(rs, rs4_, 3),
              K.P2({XE.Regs.get(rs4_, 3) == St.Val64(vx) : Word(64n)}, K.P2({XE.Regs.get(rs4_, 11) == St.Val64(vy) : Word(64n)},
                   {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4_)) == U32.is_zero(U32{wc}) : Bool})))))))>>,
            step.load_slot(e, rs3, xbytes, bits, ctx, x, 3, {==}, {==}, {==},
              (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
              (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
              cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, x, 3, o), Xe.pure.load_slot(ctx, x, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lx)),
            +k4 => hk4 => hst4 =>
              (Nat.add(k1, Nat.add(1n, Nat.add(k3, k4))), (rs4,
                (nat.le.add(k1, 2n, Nat.add(1n, Nat.add(k3, k4)), 5n, hk1, nat.le.add(1n, 1n, Nat.add(k3, k4), 4n, {==}, nat.le.add(k3, 2n, k4, 2n, hk3, hk4))),
                (XSt.steps.trans(k1, Nat.add(1n, Nat.add(k3, k4)), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), hst1,
                   XSt.steps.trans(1n, Nat.add(k3, k4), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), hst2,
                     XSt.steps.trans(k3, k4, Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), hst3, hst4))),
                (erip4,
                (pinned.set_scratch(XE.Regs.set_rip(rs3, rip4_raw), rsp, rbp, 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), Iv.pinned.set_rip(rs3, rsp, rbp, rip4_raw, hp3), Inl{{==}}),
                (slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), {==}, {==}, slot_regs_eq.set_rip(rs, rs3, rip4_raw, hslots3)),
                (Equal.trans(Word(64n), XE.Regs.get(rs4, 3), Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), St.Val64(vx),
                   St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip4_raw), 3, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), {==}),
                   (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, erbp3) : {Iv.SlotVal(rs3, xbytes, _, ctx, x) == St.Val64(vx) : Word(64n)};
                    Equal.trans(Word(64n), Iv.SlotVal(rs3, xbytes, rbp, ctx, x), Iv.SlotVal(rs, xbytes, rbp, ctx, x), St.Val64(vx),
                      slot_val.of_regs.if(U32.is_lt(x, 8), rs, rs3, xbytes, rbp, ctx, x, {==}, hslots3),
                      (%ef_x : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vx) : Word(64n)}; hvx0)))),
                (Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_raw), 11), St.Val64(vy),
                   St.regs.get.set.ne(XE.Regs.set_rip(rs3, rip4_raw), 3, 11, Iv.SlotVal(rs3, xbytes, XE.Regs.get(rs3, 5), ctx, x), {==}, {==}, {==}),
                   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_raw), 11), XE.Regs.get(rs3, 11), St.Val64(vy), St.regs.get.set_rip(rs3, 11, rip4_raw), ey3)),
                 (%Equal.sym(XW.Flags, XE.Regs.flags(rs4), fl2, efl4) : {XW.Cond.holds(XW.Cond.e{}, _) == U32.is_zero(U32{wc}) : Bool};
                  Equal.sym(Bool, U32.is_zero(U32{wc}), Sd.Word.is_zero(32n, wc), u32.is_zero.word(wc)))))))))))))))

def use_sel_p1(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -rsp: Word(64n), -rbp: Word(64n), -rip4: Word(64n), -vx: Sx.Wasm.Value, -vy: Sx.Wasm.Value, -wc: Word(32n), -R: Data,
  res: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, XE.Regs, rs4 =>
    K.P2({Nat.is_le(k1, 7n) == True{} : Bool}, K.P2(XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits)),
    K.P2({XE.Regs.rip(rs4) == rip4 : Word(64n)}, K.P2(Iv.PinnedRegs(rs4, rsp, rbp), K.P2(SlotRegsEx(rs, rs4, 3),
    K.P2({XE.Regs.get(rs4, 3) == St.Val64(vx) : Word(64n)}, K.P2({XE.Regs.get(rs4, 11) == St.Val64(vy) : Word(64n)},
         {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4)) == U32.is_zero(U32{wc}) : Bool})))))))>>,
  f: @+k1: Nat -> @+rs4: XE.Regs -> ({Nat.is_le(k1, 7n) == True{} : Bool} ->
    XSt.Steps(k1, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits)) ->
    {XE.Regs.rip(rs4) == rip4 : Word(64n)} -> Iv.PinnedRegs(rs4, rsp, rbp) -> SlotRegsEx(rs, rs4, 3) ->
    {XE.Regs.get(rs4, 3) == St.Val64(vx) : Word(64n)} -> {XE.Regs.get(rs4, 11) == St.Val64(vy) : Word(64n)} ->
    {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs4)) == U32.is_zero(U32{wc}) : Bool} -> R)) -> R:
  (+k1, (+rs4, (hk1, (hst, (erip, (hp, (hslots, (hx, (hy, hcond))))))))) = res
  f(k1, rs4, hk1, hst, erip, hp, hslots, hx, hy, hcond)

def step.emit.select.go(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +vx: Sx.Wasm.Value, +vy: Sx.Wasm.Value, +wc: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hlt: {U32.is_lt(U32.sub(d, 1), 8) == lt8 : Bool},
  +hd_len: {U32.to_nat(d) == 3n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, rest}}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)),
    Con{Bool.pick(Sx.Wasm.Value, U32.is_zero(U32{wc}), vy, vx), rest}):
  match lt8:
    case True{}:
      +n = List.length(&2, Sx.Wasm.Value, rest)
      +x = U32.sub(d, 3)
      +y = U32.sub(d, 2)
      +c = U32.sub(d, 1)
      +vres = Bool.pick(Sx.Wasm.Value, U32.is_zero(U32{wc}), vy, vx)
      +s1 = u32.sub1.nat(d, 2n+n, hd_len)
      +ef_c = p2.fst({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool},
        p2.snd({U32.to_nat(c) == 2n+n : Nat}, K.P2({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, 1n+n, hd_len)
      +ef_y = p2.fst({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool},
        p2.snd({U32.to_nat(y) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool}), s2))
      +hyc = p2.snd({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool},
        p2.snd({U32.to_nat(y) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool}), s2))
      +s3 = u32.sub3.nat(d, n, hd_len)
      +ex_nat = p2.fst({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3)
      +ef_x = p2.fst({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool},
        p2.snd({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3))
      +hxy = p2.snd({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool},
        p2.snd({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3))
      +hy8 = u32.lt_trans(y, c, 8, hyc, hlt)
      +hx8 = u32.lt_trans(x, y, 8, hxy, hy8)
      +rx = Ob.Slot.reg(x)
      +ry = Ob.Slot.reg(y)
      +rc = Ob.Slot.reg(c)
      +hrx = St.slot_reg.lt16(x, hx8)
      +hry = St.slot_reg.lt16(y, hy8)
      +hrc = St.slot_reg.lt16(c, hlt)
      +hvc_raw = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(2n+n)) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vy, Con{vx, rest}}), hstk)
      +hstk_y = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(2n+n)) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vy, Con{vx, rest}}), hstk)
      +hvy_raw = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(1n+n)) == St.Val64(vy) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vx, rest}), hstk_y)
      +hstk_x = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(1n+n)) == St.Val64(vy) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vx, rest}), hstk_y)
      +hvx_raw = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vx) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_x)
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vx) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk_x)
      +evc: {XE.Regs.get(rs, rc) == Sd.Word.pad(32n, 32n, wc) : Word(64n)} =
        (%hlt : {Bool.pick(Word(64n), _, XE.Regs.get(rs, rc), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, c)))) == Sd.Word.pad(32n, 32n, wc) : Word(64n)};
         %ef_c : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}; hvc_raw)
      +evy: {XE.Regs.get(rs, ry) == St.Val64(vy) : Word(64n)} =
        (%hy8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs, ry), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, y)))) == St.Val64(vy) : Word(64n)};
         %ef_y : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vy) : Word(64n)}; hvy_raw)
      +evx: {XE.Regs.get(rs, rx) == St.Val64(vx) : Word(64n)} =
        (%hx8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs, rx), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, x)))) == St.Val64(vx) : Word(64n)};
         %ef_x : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(vx) : Word(64n)}; hvx_raw)
      +bs_all = Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d))
      +bs_t = Xe.pure.bs(o => Ob.X.rr32(133, rc, rc, o), Xe.pure.rr32(133, rc, rc))
      +bs_cm = Xe.pure.bs(o => Ob.X.cmove(rx, ry, o), Xe.pure.cmove(rx, ry))
      +ebs = pure.select.t(ctx, d, hlt)
      +l_t = List.length(&2, Word(8n), bs_t)
      +el_t = len.rr32(133, rc, rc)
      +l_t_raw = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(rc), 0, Ob.Reg.hi(rc)), 2n)
      +l_all = List.length(&2, Word(8n), bs_all)
      +el_all: {l_all == Nat.add(l_t, 4n) : Nat} =
        Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_t, bs_cm)), Nat.add(l_t, 4n),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_t, bs_cm), ebs), list.len.kapp(Word(8n), bs_t, bs_cm))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_t))
      +sp = code_span.app(bs_all, bs_t, bs_cm, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
      +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
      +hc_cm = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
      +fl1 = XW.Flags.logic(32n, wc)
      +hev1: {XE.Alu.eval32(XS.AluOp.test{}, XE.Regs.get(rs, rc), XE.Regs.get(rs, rc)) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl1, False{}} : XE.AluRes} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, rc), Sd.Word.pad(32n, 32n, wc), evc) : {XE.Alu.eval32(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl1, False{}} : XE.AluRes};
         %Equal.sym(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, wc)), wc, lo32.pad32(wc)) : {XE.Alu.eval32.go(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl1, False{}} : XE.AluRes};
         %Equal.sym(Word(32n), Word.and(32n, wc, wc), wc, word.and.self(32n, wc)) : {XE.AluRes{Sd.Word.pad(32n, 32n, wc), XW.Flags.logic(32n, _), False{}} == XE.AluRes{Sd.Word.pad(32n, 32n, wc), fl1, False{}} : XE.AluRes}; {==})
      +hst1 = step.alu32.f(e, rs, xbytes, bits, 133, XS.AluOp.test{}, rc, rc, Sd.Word.pad(32n, 32n, wc), fl1, dec.op.test, {==}, hev1, hrc, hrc, cs, hc_t)
      +rip1_raw = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_t_raw))
      +rs1 = XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1_raw), fl1)
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1_raw, rip1,
          Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1_raw)), rip1_raw, St.regs.rip.set_flags(XE.Regs.set_rip(rs, rip1_raw), fl1), Mc.regs.rip.set_rip(rs, rip1_raw)),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), l_t_raw, l_t, Equal.sym(Nat, l_t, l_t_raw, el_t)))
      +hp1 = pinned.set_flags(XE.Regs.set_rip(rs, rip1_raw), rsp, rbp, fl1, Iv.pinned.set_rip(rs, rsp, rbp, rip1_raw, hp))
      +hslots1 = slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs, rip1_raw), fl1, slot_regs_eq.set_rip(rs, rs, rip1_raw, slot_regs_eq.refl(rs)))
      +hcond1: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == U32.is_zero(U32{wc}) : Bool} =
        (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl1, regs.flags.set_flags(XE.Regs.set_rip(rs, rip1_raw), fl1)) : {XW.Cond.holds(XW.Cond.e{}, _) == U32.is_zero(U32{wc}) : Bool};
         Equal.sym(Bool, U32.is_zero(U32{wc}), Sd.Word.is_zero(32n, wc), u32.is_zero.word(wc)))
      +hst2 = Mc.step.cmove(e, rs1, xbytes, bits, rx, ry, hrx, hry, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_cm))
      +rs2 = Mc.Cmove.regs(rs1, rx, ry)
      +cp = cmove.props(U32.is_zero(U32{wc}), rs1, rsp, rbp, rx, ry, hcond1, hrx,
        St.slot_reg.ne_reserved(x, 4, hx8, {==}), St.slot_reg.ne_reserved(x, 5, hx8, {==}),
        St.slot_reg.ne_reserved(x, 12, hx8, {==}), St.slot_reg.ne_reserved(x, 13, hx8, {==}),
        St.slot_reg.ne_reserved(x, 14, hx8, {==}), St.slot_reg.ne_reserved(x, 15, hx8, {==}), hp1)
      +erip2_raw = p2.fst({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)) : Word(64n)},
        K.P2(Iv.PinnedRegs(rs2, rsp, rbp), K.P2({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx))), cp)
      +cp_r1 = p2.snd({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)) : Word(64n)},
        K.P2(Iv.PinnedRegs(rs2, rsp, rbp), K.P2({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx))), cp)
      +hp2 = p2.fst(Iv.PinnedRegs(rs2, rsp, rbp), K.P2({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx)), cp_r1)
      +cp_r2 = p2.snd(Iv.PinnedRegs(rs2, rsp, rbp), K.P2({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx)), cp_r1)
      +hget2_raw = p2.fst({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx), cp_r2)
      +hslots2_1 = p2.snd({XE.Regs.get(rs2, rx) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)) : Word(64n)}, SlotRegsEx(rs1, rs2, rx), cp_r2)
      +evx1: {XE.Regs.get(rs1, rx) == St.Val64(vx) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, rx), XE.Regs.get(XE.Regs.set_rip(rs, rip1_raw), rx), St.Val64(vx), St.regs.get.set_flags(XE.Regs.set_rip(rs, rip1_raw), rx, fl1),
          Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip1_raw), rx), XE.Regs.get(rs, rx), St.Val64(vx), St.regs.get.set_rip(rs, rx, rip1_raw), evx))
      +evy1: {XE.Regs.get(rs1, ry) == St.Val64(vy) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, ry), XE.Regs.get(XE.Regs.set_rip(rs, rip1_raw), ry), St.Val64(vy), St.regs.get.set_flags(XE.Regs.set_rip(rs, rip1_raw), ry, fl1),
          Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip1_raw), ry), XE.Regs.get(rs, ry), St.Val64(vy), St.regs.get.set_rip(rs, ry, rip1_raw), evy))
      +hget2: {Iv.SlotVal(rs2, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vres) : Word(64n)} =
        (%Equal.sym(U32, U32.from_nat(n), x, ef_x) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(vres) : Word(64n)};
         %Equal.sym(Bool, U32.is_lt(x, 8), True{}, hx8) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, rx), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, x)))) == St.Val64(vres) : Word(64n)};
         Equal.trans(Word(64n), XE.Regs.get(rs2, rx), Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs1, ry), XE.Regs.get(rs1, rx)), St.Val64(vres),
           hget2_raw,
           (%Equal.sym(Word(64n), XE.Regs.get(rs1, ry), St.Val64(vy), evy1) : {Bool.pick(Word(64n), U32.is_zero(U32{wc}), _, XE.Regs.get(rs1, rx)) == St.Val64(vres) : Word(64n)};
            %Equal.sym(Word(64n), XE.Regs.get(rs1, rx), St.Val64(vx), evx1) : {Bool.pick(Word(64n), U32.is_zero(U32{wc}), St.Val64(vy), _) == St.Val64(vres) : Word(64n)};
            val64.pick(U32.is_zero(U32{wc}), vy, vx))))
      (2n, (rs2, (xbytes, (bits, ({==}, ({==},
        (XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hst1, hst2),
         (Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_all)),
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), Word.add(64n, rip1, XW.U64.from_nat(4n)),
              erip2_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), rip1, erip1)),
            (%Equal.sym(Nat, l_all, Nat.add(l_t, 4n), el_all) : {Word.add(64n, rip1, XW.U64.from_nat(4n)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
             Mc.add.rip.assoc(XE.Regs.rip(rs), l_t, 4n))),
          (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
            (hget2, stack_rel.of_bin(rs1, rs2, xbytes, rbp, ctx, rest, x, hx8,
              (%Equal.sym(Nat, U32.to_nat(x), n, ex_nat) : {Nat.is_le(n, _) == True{} : Bool}; K.le.refl(n)),
              hslots2_1, stack_rel.of_regs(rs, rs1, xbytes, rbp, ctx, rest, hslots1, hrest)))))))))))))
    case False{}:
      +n = List.length(&2, Sx.Wasm.Value, rest)
      +x = U32.sub(d, 3)
      +y = U32.sub(d, 2)
      +c = U32.sub(d, 1)
      +vres = Bool.pick(Sx.Wasm.Value, U32.is_zero(U32{wc}), vy, vx)
      +s1 = u32.sub1.nat(d, 2n+n, hd_len)
      +hcd = p2.snd({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool},
        p2.snd({U32.to_nat(c) == 2n+n : Nat}, K.P2({U32.from_nat(2n+n) == c : U32}, {U32.is_lt(c, d) == True{} : Bool}), s1))
      +s2 = u32.sub2.nat(d, 1n+n, hd_len)
      +hyc = p2.snd({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool},
        p2.snd({U32.to_nat(y) == 1n+n : Nat}, K.P2({U32.from_nat(1n+n) == y : U32}, {U32.is_lt(y, c) == True{} : Bool}), s2))
      +s3 = u32.sub3.nat(d, n, hd_len)
      +ex_nat = p2.fst({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3)
      +ef_x = p2.fst({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool},
        p2.snd({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3))
      +hxd = u32.lt_trans(x, y, d,
        p2.snd({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool},
          p2.snd({U32.to_nat(x) == n : Nat}, K.P2({U32.from_nat(n) == x : U32}, {U32.is_lt(x, y) == True{} : Bool}), s3)),
        u32.lt_trans(y, c, d, hyc, hcd))
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vx) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest),
        p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(1n+n)) == St.Val64(vy) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vx, rest}),
          p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(2n+n)) == Sd.Word.pad(32n, 32n, wc) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, Con{vy, Con{vx, rest}}), hstk)))
      +bs_all = Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d))
      +bs_lc = Xe.pure.bs(o => Ob.Load.slot(ctx, c, 11, o), Xe.pure.load_slot(ctx, c, 11))
      +bs_t = Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, o), Xe.pure.rr32(133, 11, 11))
      +bs_ly = Xe.pure.bs(o => Ob.Load.slot(ctx, y, 11, o), Xe.pure.load_slot(ctx, y, 11))
      +bs_lx = Xe.pure.bs(o => Ob.Load.slot(ctx, x, 3, o), Xe.pure.load_slot(ctx, x, 3))
      +bs_cm = Xe.pure.bs(o => Ob.X.cmove(3, 11, o), Xe.pure.cmove(3, 11))
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, x, 3, o), Xe.pure.store_slot(ctx, x, 3))
      +bs_56 = K.app(Word(8n), bs_cm, bs_st)
      +bs_46 = K.app(Word(8n), bs_lx, bs_56)
      +bs_36 = K.app(Word(8n), bs_ly, bs_46)
      +bs_26 = K.app(Word(8n), bs_t, bs_36)
      +ebs = pure.select.f(ctx, d, hlt)
      +l_lc = List.length(&2, Word(8n), bs_lc)
      +l_ly = List.length(&2, Word(8n), bs_ly)
      +l_lx = List.length(&2, Word(8n), bs_lx)
      +l_st = List.length(&2, Word(8n), bs_st)
      +l_56 = List.length(&2, Word(8n), bs_56)
      +l_46 = List.length(&2, Word(8n), bs_46)
      +l_36 = List.length(&2, Word(8n), bs_36)
      +l_26 = List.length(&2, Word(8n), bs_26)
      +l_all = List.length(&2, Word(8n), bs_all)
      +el_56 = list.len.kapp(Word(8n), bs_cm, bs_st)
      +el_46 = list.len.kapp(Word(8n), bs_lx, bs_56)
      +el_36 = list.len.kapp(Word(8n), bs_ly, bs_46)
      +el_26 = list.len.kapp(Word(8n), bs_t, bs_36)
      +el_all: {l_all == Nat.add(l_lc, l_26) : Nat} =
        Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_lc, bs_26)), Nat.add(l_lc, l_26),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_lc, bs_26), ebs), list.len.kapp(Word(8n), bs_lc, bs_26))
      +rip0 = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(l_lc))
      +rip2 = Word.add(64n, rip1, XW.U64.from_nat(3n))
      +rip3 = Word.add(64n, rip2, XW.U64.from_nat(l_ly))
      +rip4 = Word.add(64n, rip3, XW.U64.from_nat(l_lx))
      +rip5 = Word.add(64n, rip4, XW.U64.from_nat(4n))
      +sp1 = code_span.app(bs_all, bs_lc, bs_26, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
      +hc_lc = p2.fst(Mc.CodeSpan(bs_lc, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_26, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +hc_26 = p2.snd(Mc.CodeSpan(bs_lc, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_26, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +sp2 = Mc.code_span.split_k(bs_t, bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_26)
      +hc_t = p2.fst(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +hc_36 = p2.snd(Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_36, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +sp3 = Mc.code_span.split_k(bs_ly, bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_36)
      +hc_ly = p2.fst(Mc.CodeSpan(bs_ly, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp3)
      +hc_46 = p2.snd(Mc.CodeSpan(bs_ly, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), Mc.CodeSpan(bs_46, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), sp3)
      +sp4 = Mc.code_span.split_k(bs_lx, bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hc_46)
      +hc_lx = p2.fst(Mc.CodeSpan(bs_lx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
      +hc_56 = p2.snd(Mc.CodeSpan(bs_lx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3), Mc.CodeSpan(bs_56, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), sp4)
      +sp5 = Mc.code_span.split_k(bs_cm, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_56)
      +hc_cm = p2.fst(Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
      +hc_st = p2.snd(Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5), sp5)
      use_sel_p1(e, rs, xbytes, bits, rsp, rbp, rip4, vx, vy, wc, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        step.select.slow.p1(e, rs, xbytes, bits, ctx, d, rsp, rbp, vx, vy, wc, rest, hd_len, hfs, hp, hstk, cs, hc_lc, hc_t, hc_ly, hc_lx),
        +k1 => +rs4 => hk1 => hst14 => +erip4 => +hp4 => +hslots4 => hx4 => hy4 => hcond4 =>
          +hst5 = Mc.step.cmove(e, rs4, xbytes, bits, 3, 11, {==}, {==}, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(bs_cm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_cm))
          +rs5 = Mc.Cmove.regs(rs4, 3, 11)
          +cp = cmove.props(U32.is_zero(U32{wc}), rs4, rsp, rbp, 3, 11, hcond4, {==}, {==}, {==}, {==}, {==}, {==}, {==}, hp4)
          +erip5_raw = p2.fst({XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n)) : Word(64n)},
            K.P2(Iv.PinnedRegs(rs5, rsp, rbp), K.P2({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3))), cp)
          +cp_r1 = p2.snd({XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n)) : Word(64n)},
            K.P2(Iv.PinnedRegs(rs5, rsp, rbp), K.P2({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3))), cp)
          +hp5 = p2.fst(Iv.PinnedRegs(rs5, rsp, rbp), K.P2({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3)), cp_r1)
          +cp_r2 = p2.snd(Iv.PinnedRegs(rs5, rsp, rbp), K.P2({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3)), cp_r1)
          +hget5_raw = p2.fst({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3), cp_r2)
          +hslots5_4 = p2.snd({XE.Regs.get(rs5, 3) == Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)) : Word(64n)}, SlotRegsEx(rs4, rs5, 3), cp_r2)
          +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs5), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n)), rip5,
              erip5_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs4), rip4, erip4))
          +hres5: {XE.Regs.get(rs5, 3) == St.Val64(vres) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs5, 3), Bool.pick(Word(64n), U32.is_zero(U32{wc}), XE.Regs.get(rs4, 11), XE.Regs.get(rs4, 3)), St.Val64(vres),
              hget5_raw,
              (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), St.Val64(vy), hy4) : {Bool.pick(Word(64n), U32.is_zero(U32{wc}), _, XE.Regs.get(rs4, 3)) == St.Val64(vres) : Word(64n)};
               %Equal.sym(Word(64n), XE.Regs.get(rs4, 3), St.Val64(vx), hx4) : {Bool.pick(Word(64n), U32.is_zero(U32{wc}), St.Val64(vy), _) == St.Val64(vres) : Word(64n)};
               val64.pick(U32.is_zero(U32{wc}), vy, vx)))
          +hslots5 = slot_regs_ex.trans_same(rs, rs4, rs5, 3, hslots4, hslots5_4)
          use_store(e, rs5, xbytes, bits, ctx, x, 3, rsp, rbp, rest, vres, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
            step.store_slot(e, rs5, xbytes, bits, ctx, x, 3, rsp, rbp, rest, vres, {==}, ef_x,
              (%Equal.sym(Nat, U32.to_nat(x), n, ex_nat) : {Nat.is_le(n, _) == True{} : Bool}; K.le.refl(n)),
              hres5, hfs, spills_fit.slot(ctx, d, x, hxd, hsf), hp5,
              stack_rel.of_regs(rs, rs5, xbytes, rbp, ctx, rest, hslots5, hrest),
              cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_st)),
            +k6 => +rs6 => +xb6 => hk6 => hst6 => erip6_raw => hp6 => hbel6 => hstk6 =>
              +k_tot = Nat.add(k1, Nat.add(1n, k6))
              (k_tot, (rs6, (xb6, (bits,
                (nat.ge1.add_r(k1, Nat.add(1n, k6), nat.ge1.add_l(1n, k6, {==})),
                 (K.le.trans(k_tot, 10n, 24n, nat.le.add(k1, 7n, Nat.add(1n, k6), 3n, hk1, nat.le.add(1n, 1n, k6, 2n, {==}, hk6)), {==}),
                  (XSt.steps.trans(k1, Nat.add(1n, k6), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), Mc.StateOf(e, rs6, xb6, bits), hst14,
                     XSt.steps.trans(1n, k6, Mc.StateOf(e, rs4, xbytes, bits), Mc.StateOf(e, rs5, xbytes, bits), Mc.StateOf(e, rs6, xb6, bits), hst5, hst6)),
                   (Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, rip5, XW.U64.from_nat(l_st)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                      Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(l_st)), Word.add(64n, rip5, XW.U64.from_nat(l_st)),
                        erip6_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_st)), XE.Regs.rip(rs5), rip5, erip5)),
                      Equal.trans(Word(64n), Word.add(64n, rip5, XW.U64.from_nat(l_st)), Word.add(64n, rip4, XW.U64.from_nat(l_56)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                        (%Equal.sym(Nat, l_56, Nat.add(4n, l_st), el_56) : {Word.add(64n, rip5, XW.U64.from_nat(l_st)) == Word.add(64n, rip4, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip4, 4n, l_st)),
                        Equal.trans(Word(64n), Word.add(64n, rip4, XW.U64.from_nat(l_56)), Word.add(64n, rip3, XW.U64.from_nat(l_46)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                          (%Equal.sym(Nat, l_46, Nat.add(l_lx, l_56), el_46) : {Word.add(64n, rip4, XW.U64.from_nat(l_56)) == Word.add(64n, rip3, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip3, l_lx, l_56)),
                          Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(l_46)), Word.add(64n, rip2, XW.U64.from_nat(l_36)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                            (%Equal.sym(Nat, l_36, Nat.add(l_ly, l_46), el_36) : {Word.add(64n, rip3, XW.U64.from_nat(l_46)) == Word.add(64n, rip2, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip2, l_ly, l_46)),
                            Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(l_36)), Word.add(64n, rip1, XW.U64.from_nat(l_26)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                              (%Equal.sym(Nat, l_26, Nat.add(3n, l_36), el_26) : {Word.add(64n, rip2, XW.U64.from_nat(l_36)) == Word.add(64n, rip1, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip1, 3n, l_36)),
                              (%Equal.sym(Nat, l_all, Nat.add(l_lc, l_26), el_all) : {Word.add(64n, rip1, XW.U64.from_nat(l_26)) == Word.add(64n, rip0, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip0, l_lc, l_26))))))),
                    (hp6, (hbel6, hstk6))))))))))))

def step.emit.select(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +vx: Sx.Wasm.Value, +vy: Sx.Wasm.Value, +wc: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 3n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{wc}}, Con{vy, Con{vx, rest}}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.select(ctx, d, o), Xe.pure.select(ctx, d)),
    Con{Bool.pick(Sx.Wasm.Value, U32.is_zero(U32{wc}), vy, vx), rest}):
  step.emit.select.go(U32.is_lt(U32.sub(d, 1), 8), e, rs, xbytes, bits, ctx, d, rsp, rbp, vx, vy, wc, rest, {==}, hd_len, hfs, hsf, hp, hstk, cs, hc)

# Generic 2-way unary op combinator (eqz, eqz32, wrap, extend, extend_s)
def UnStep(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +vres: Word(64n)) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2({XE.Regs.get(rs2, dst) == vres : Word(64n)},
         SlotRegsEx(rs, rs2, dst)))))))>>

def use_un(-e: Mc.Env, -rs: XE.Regs, -xbytes: XM.Bytes, -bits: List<&2, Bool>,
  -rsp: Word(64n), -rbp: Word(64n), -dst: U32, -bs: Bs(), -vres: Word(64n), -R: Data,
  res: UnStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, vres),
  f: @+k: Nat -> @+rs2: XE.Regs -> ({Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 3n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> {XE.Regs.get(rs2, dst) == vres : Word(64n)} -> SlotRegsEx(rs, rs2, dst) -> R)) -> R:
  (+k, (+rs2, (hge, (hle, (hst, (erip, (hp, (hget, hslots)))))))) = res
  f(k, rs2, hge, hle, hst, erip, hp, hget, hslots)

def scratch.lt16(+tmp: U32, h: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>) -> {U32.is_lt(tmp, 16) == True{} : Bool}:
  match h:
    case Inl{e}: %Equal.sym(U32, tmp, 3, e) : {U32.is_lt(_, 16) == True{} : Bool}; {==}
    case Inr{e}: %Equal.sym(U32, tmp, 11, e) : {U32.is_lt(_, 16) == True{} : Bool}; {==}

def scratch.ne(+tmp: U32, +r: U32, h: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>,
  h3: {U32.is_eq(3, r) == False{} : Bool}, h11: {U32.is_eq(11, r) == False{} : Bool}) -> {U32.is_eq(tmp, r) == False{} : Bool}:
  match h:
    case Inl{e}: %Equal.sym(U32, tmp, 3, e) : {U32.is_eq(_, r) == False{} : Bool}; h3
    case Inr{e}: %Equal.sym(U32, tmp, 11, e) : {U32.is_eq(_, r) == False{} : Bool}; h11

def scratch.reserved(+tmp: U32, h: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>) -> {St.IsReserved(tmp) == True{} : Bool}:
  match h:
    case Inl{e}: %Equal.sym(U32, tmp, 3, e) : {St.IsReserved(_) == True{} : Bool}; {==}
    case Inr{e}: %Equal.sym(U32, tmp, 11, e) : {St.IsReserved(_) == True{} : Bool}; {==}

def slot_regs_eq.of_scratch(+rs0: XE.Regs, +rs1: XE.Regs, +tmp: U32,
  h: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>, hs: SlotRegsEx(rs0, rs1, tmp)) -> SlotRegsEx(rs0, rs1, 3):
  match h:
    case Inl{e}: %e : SlotRegsEx(rs0, rs1, _); hs
    case Inr{e}:
      +h11: SlotRegsEx(rs0, rs1, 11) = (%e : SlotRegsEx(rs0, rs1, _); hs)
      h11

def step.un1.go(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +tmp: U32, +htmp: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>,
  +rsp: Word(64n), +rbp: Word(64n),
  +va: Sx.Wasm.Value, +vres: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  bs_of: U32 -> Bs(), +bs_all: Bs(),
  +hlt: {U32.is_lt(U32.sub(d, 1), 8) == lt8 : Bool},
  et: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool} -> {bs_all == bs_of(Ob.Slot.reg(U32.sub(d, 1))) : Bs()},
  ef: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool} ->
    {bs_all == K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), tmp, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), tmp)),
               K.app(Word(8n), bs_of(tmp),
                               Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 1), tmp, o), Xe.pure.store_slot(ctx, U32.sub(d, 1), tmp)))) : Bs()},
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{va, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  hcore: @+rs0: XE.Regs -> @+dst: U32 ->
    ({U32.is_lt(dst, 16) == True{} : Bool} ->
     {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
     {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
     {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
     {XE.Regs.get(rs0, dst) == St.Val64(va) : Word(64n)} ->
     Iv.PinnedRegs(rs0, rsp, rbp) ->
     Mc.CodeSpan(bs_of(dst), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) ->
     UnStep(e, rs0, xbytes, bits, rsp, rbp, dst, bs_of(dst), St.Val64(vres)))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}):
  match lt8:
    case True{}:
      +n = List.length(&2, Sx.Wasm.Value, rest)
      +a = U32.sub(d, 1)
      +s1 = u32.sub1.nat(d, n, hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1)
      +ef_a = p2.fst({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool},
        p2.snd({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1))
      +ra = Ob.Slot.reg(a)
      +hva_raw = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(va) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk)
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(va) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk)
      +eva: {XE.Regs.get(rs, ra) == St.Val64(va) : Word(64n)} =
        (%hlt : {Bool.pick(Word(64n), _, XE.Regs.get(rs, ra), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(va) : Word(64n)};
         %ef_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva_raw)
      +ebs = et(hlt)
      +bs_op = bs_of(ra)
      use_un(e, rs, xbytes, bits, rsp, rbp, ra, bs_op, St.Val64(vres), OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        hcore(rs, ra, St.slot_reg.lt16(a, hlt),
          St.slot_reg.ne_reserved(a, 4, hlt, {==}), St.slot_reg.ne_reserved(a, 5, hlt, {==}),
          St.slot_reg.ne_reserved(a, 12, hlt, {==}), St.slot_reg.ne_reserved(a, 13, hlt, {==}),
          St.slot_reg.ne_reserved(a, 14, hlt, {==}), St.slot_reg.ne_reserved(a, 15, hlt, {==}),
          eva, hp, (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)),
        +k => +rs2 => hge => hle => hst => herip => hp2 => hget => hslots =>
          +hva2: {Iv.SlotVal(rs2, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(vres) : Word(64n)} =
            (%Equal.sym(U32, U32.from_nat(n), a, ef_a) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(vres) : Word(64n)};
             %Equal.sym(Bool, U32.is_lt(a, 8), True{}, hlt) : {Bool.pick(Word(64n), _, XE.Regs.get(rs2, ra), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, a)))) == St.Val64(vres) : Word(64n)};
             hget)
          (k, (rs2, (xbytes, (bits, (hge, (K.le.trans(k, 3n, 24n, hle, {==}), (hst,
            ((%Equal.sym(Bs(), bs_all, bs_op, ebs) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; herip),
             (hp2, (below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Ctx.m(ctx)))),
               (hva2, stack_rel.of_bin(rs, rs2, xbytes, rbp, ctx, rest, a, hlt,
                 (%Equal.sym(Nat, U32.to_nat(a), n, ea_nat) : {Nat.is_le(n, _) == True{} : Bool}; K.le.refl(n)), hslots, hrest)))))))))))))
    case False{}:
      (_, (+hhi, (+hle, _))) = hfs
      +n = List.length(&2, Sx.Wasm.Value, rest)
      +a = U32.sub(d, 1)
      +s1 = u32.sub1.nat(d, n, hd_len)
      +ea_nat = p2.fst({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1)
      +ef_a = p2.fst({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool},
        p2.snd({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1))
      +had = p2.snd({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool},
        p2.snd({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1))
      +hva_raw = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(va) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk)
      +hrest = p2.snd({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(va) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk)
      +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, tmp, o), Xe.pure.load_slot(ctx, a, tmp))
      +bs_op = bs_of(tmp)
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, tmp, o), Xe.pure.store_slot(ctx, a, tmp))
      +bs_23 = K.app(Word(8n), bs_op, bs_st)
      +ebs = ef(hlt)
      +l_la = List.length(&2, Word(8n), bs_la)
      +l_op = List.length(&2, Word(8n), bs_op)
      +l_st = List.length(&2, Word(8n), bs_st)
      +l_23 = List.length(&2, Word(8n), bs_23)
      +l_all = List.length(&2, Word(8n), bs_all)
      +el_23 = list.len.kapp(Word(8n), bs_op, bs_st)
      +el_all: {l_all == Nat.add(l_la, l_23) : Nat} =
        Equal.trans(Nat, l_all, List.length(&2, Word(8n), K.app(Word(8n), bs_la, bs_23)), Nat.add(l_la, l_23),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_la, bs_23), ebs), list.len.kapp(Word(8n), bs_la, bs_23))
      +rip0 = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(l_la))
      +rip2 = Word.add(64n, rip1, XW.U64.from_nat(l_op))
      +sp1 = code_span.app(bs_all, bs_la, bs_23, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
      +hc_la = p2.fst(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_23, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +hc_23 = p2.snd(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0), Mc.CodeSpan(bs_23, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +sp2 = Mc.code_span.split_k(bs_op, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_23)
      +hc_op = p2.fst(Mc.CodeSpan(bs_op, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +hc_st = p2.snd(Mc.CodeSpan(bs_op, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2), sp2)
      +erbp0 = pinned.rbp(rs, rsp, rbp, hp)
      +ht16 = scratch.lt16(tmp, htmp)
      +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), tmp, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
          St.regs.rip.set(XE.Regs.set_rip(rs, rip1), tmp, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), ht16), Mc.regs.rip.set_rip(rs, rip1))
      +hp1 = pinned.set_scratch(XE.Regs.set_rip(rs, rip1), rsp, rbp, tmp, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), htmp)
      +hslots1 = slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), tmp, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), ht16,
        scratch.reserved(tmp, htmp),
        slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))
      +eva1: {XE.Regs.get(rs1, tmp) == St.Val64(va) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, tmp), Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), St.Val64(va),
          St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), tmp, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), ht16),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {Iv.SlotVal(rs, xbytes, _, ctx, a) == St.Val64(va) : Word(64n)};
           %ef_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(va) : Word(64n)}; hva_raw))
      use_load(e, rs, xbytes, bits, ctx, a, tmp, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
        step.load_slot(e, rs, xbytes, bits, ctx, a, tmp, ht16, scratch.ne(tmp, 4, htmp, {==}, {==}), scratch.ne(tmp, 5, htmp, {==}, {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
          cs, hc_la),
        +k1 => hk1 => hst1 =>
          use_un(e, rs1, xbytes, bits, rsp, rbp, tmp, bs_op, St.Val64(vres), OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
            hcore(rs1, tmp, ht16,
              scratch.ne(tmp, 4, htmp, {==}, {==}), scratch.ne(tmp, 5, htmp, {==}, {==}),
              scratch.ne(tmp, 12, htmp, {==}, {==}), scratch.ne(tmp, 13, htmp, {==}, {==}),
              scratch.ne(tmp, 14, htmp, {==}, {==}), scratch.ne(tmp, 15, htmp, {==}, {==}),
              eva1, hp1, (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_op, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_op)),
            +k2 => +rs2 => hge2 => hk2 => hst2 => +herip2_raw => hp2 => hres2 => hslots2_1 =>
              +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(l_op)), rip2,
                  herip2_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_op)), XE.Regs.rip(rs1), rip1, erip1))
              +hslots2 = slot_regs_ex.trans_same(rs, rs1, rs2, 3, hslots1, slot_regs_eq.of_scratch(rs1, rs2, tmp, htmp, hslots2_1))
              use_store(e, rs2, xbytes, bits, ctx, a, tmp, rsp, rbp, rest, vres, OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}),
                step.store_slot(e, rs2, xbytes, bits, ctx, a, tmp, rsp, rbp, rest, vres, ht16, ef_a,
                  (%Equal.sym(Nat, U32.to_nat(a), n, ea_nat) : {Nat.is_le(n, _) == True{} : Bool}; K.le.refl(n)),
                  hres2, hfs, spills_fit.slot(ctx, d, a, had, hsf), hp2,
                  stack_rel.of_regs(rs, rs2, xbytes, rbp, ctx, rest, hslots2, hrest),
                  cs, (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_st)),
                +k3 => +rs3 => +xb3 => hk3 => hst3 => erip3_raw => hp3 => hbel3 => hstk3 =>
                  +k_tot = Nat.add(k1, Nat.add(k2, k3))
                  (k_tot, (rs3, (xb3, (bits,
                    (nat.ge1.add_r(k1, Nat.add(k2, k3), nat.ge1.add_l(k2, k3, hge2)),
                     (K.le.trans(k_tot, 7n, 24n, nat.le.add(k1, 2n, Nat.add(k2, k3), 5n, hk1, nat.le.add(k2, 3n, k3, 2n, hk2, hk3)), {==}),
                      (XSt.steps.trans(k1, Nat.add(k2, k3), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs3, xb3, bits), hst1,
                         XSt.steps.trans(k2, k3, Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xb3, bits), hst2, hst3)),
                       (Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, rip2, XW.U64.from_nat(l_st)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                          Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(l_st)), Word.add(64n, rip2, XW.U64.from_nat(l_st)),
                            erip3_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l_st)), XE.Regs.rip(rs2), rip2, erip2)),
                          Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(l_st)), Word.add(64n, rip1, XW.U64.from_nat(l_23)), Word.add(64n, rip0, XW.U64.from_nat(l_all)),
                            (%Equal.sym(Nat, l_23, Nat.add(l_op, l_st), el_23) : {Word.add(64n, rip2, XW.U64.from_nat(l_st)) == Word.add(64n, rip1, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip1, l_op, l_st)),
                            (%Equal.sym(Nat, l_all, Nat.add(l_la, l_23), el_all) : {Word.add(64n, rip1, XW.U64.from_nat(l_23)) == Word.add(64n, rip0, XW.U64.from_nat(_)) : Word(64n)}; Mc.add.rip.assoc(rip0, l_la, l_23)))),
                        (hp3, (hbel3, hstk3)))))))))))))

def step.un1(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +tmp: U32, +htmp: Either<&2, &2, {tmp == 3 : U32}, {tmp == 11 : U32}>,
  +rsp: Word(64n), +rbp: Word(64n),
  +va: Sx.Wasm.Value, +vres: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  bs_of: U32 -> Bs(), +bs_all: Bs(),
  et: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool} -> {bs_all == bs_of(Ob.Slot.reg(U32.sub(d, 1))) : Bs()},
  ef: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool} ->
    {bs_all == K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), tmp, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), tmp)),
               K.app(Word(8n), bs_of(tmp),
                               Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 1), tmp, o), Xe.pure.store_slot(ctx, U32.sub(d, 1), tmp)))) : Bs()},
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{va, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  hcore: @+rs0: XE.Regs -> @+dst: U32 ->
    ({U32.is_lt(dst, 16) == True{} : Bool} ->
     {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
     {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
     {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
     {XE.Regs.get(rs0, dst) == St.Val64(va) : Word(64n)} ->
     Iv.PinnedRegs(rs0, rsp, rbp) ->
     Mc.CodeSpan(bs_of(dst), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) ->
     UnStep(e, rs0, xbytes, bits, rsp, rbp, dst, bs_of(dst), St.Val64(vres)))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{vres, rest}):
  step.un1.go(U32.is_lt(U32.sub(d, 1), 8), e, rs, xbytes, bits, ctx, d, tmp, htmp, rsp, rbp, va, vres, rest, bs_of, bs_all, {==}, et, ef, hd_len, hfs, hsf, hp, hstk, cs, hc, hcore)

def dec.setcc.e(+tail: Bs()) ->
  {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(148), Con{Sd.Byte.from_u32(195), tail}}}}) ==
   Some{XD.Decoded{4n, XS.Instr.setcc{XW.Cond.e{}, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  {==}

def pure.eqz.t(+is64: Bool, +ctx: Ob.Ctx, +d: U32, hlt: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.eqz(is64, ctx, d, o), Xe.pure.eqz(is64, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.test.sz(is64, Ob.Slot.reg(U32.sub(d, 1)), o), Xe.pure.test_sz(is64, Ob.Slot.reg(U32.sub(d, 1)))),
                   Xe.pure.bs(o => Ob.X.setcc(148, Ob.Slot.reg(U32.sub(d, 1)), o), Xe.pure.setcc(148, Ob.Slot.reg(U32.sub(d, 1))))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -f1: Ob.Out -> Ob.Out = o => Ob.X.test.sz(is64, ra, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.setcc(148, ra, o)
  -fa: Ob.Out -> Ob.Out = o => f2(f1(o))
  -pa: Xe.Pure(fa) = Xe.pure.then(f1, f2, Xe.pure.test_sz(is64, ra), Xe.pure.setcc(148, ra))
  -fb: Ob.Out -> Ob.Out = o1 => Ob.Store.slot(ctx, a, 3, Ob.X.setcc(148, 3, Ob.X.test.sz(is64, 3, Ob.Load.slot(ctx, a, 3, o1))))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(o => Ob.Load.slot(ctx, a, 3, o), o => Ob.Store.slot(ctx, a, 3, Ob.X.setcc(148, 3, Ob.X.test.sz(is64, 3, o))),
      Xe.pure.load_slot(ctx, a, 3),
      Xe.pure.then(o => Ob.X.test.sz(is64, 3, o), o => Ob.Store.slot(ctx, a, 3, Ob.X.setcc(148, 3, o)),
        Xe.pure.test_sz(is64, 3),
        Xe.pure.then(o => Ob.X.setcc(148, 3, o), o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.setcc(148, 3), Xe.pure.store_slot(ctx, a, 3))))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.eqz(is64, ctx, d, o), Xe.pure.eqz(is64, ctx, d)),
    Xe.pure.bs(fa, pa),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.test_sz(is64, ra)), Xe.pure.bs(f2, Xe.pure.setcc(148, ra))),
    pure.if.t(U32.is_lt(a, 8), fa, fb, pa, pb, hlt),
    pure.bs.then2_nested(f1, f2, Xe.pure.test_sz(is64, ra), Xe.pure.setcc(148, ra)))

def pure.eqz.f(+is64: Bool, +ctx: Ob.Ctx, +d: U32, hge: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.eqz(is64, ctx, d, o), Xe.pure.eqz(is64, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 3, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 3)),
   K.app(Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.X.test.sz(is64, 3, o), Xe.pure.test_sz(is64, 3)),
                                   Xe.pure.bs(o => Ob.X.setcc(148, 3, o), Xe.pure.setcc(148, 3))),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 1), 3, o), Xe.pure.store_slot(ctx, U32.sub(d, 1), 3)))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -f1: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, a, 3, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.test.sz(is64, 3, o)
  -f3: Ob.Out -> Ob.Out = o => Ob.X.setcc(148, 3, o)
  -f4: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, a, 3, o)
  -fa: Ob.Out -> Ob.Out = o1 => Ob.X.setcc(148, ra, Ob.X.test.sz(is64, ra, o1))
  -pa: Xe.Pure(fa) = Xe.pure.then(o => Ob.X.test.sz(is64, ra, o), o => Ob.X.setcc(148, ra, o), Xe.pure.test_sz(is64, ra), Xe.pure.setcc(148, ra))
  -fb: Ob.Out -> Ob.Out = o => f4(f3(f2(f1(o))))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(f1, o => f4(f3(f2(o))), Xe.pure.load_slot(ctx, a, 3),
      Xe.pure.then(f2, o => f4(f3(o)), Xe.pure.test_sz(is64, 3),
        Xe.pure.then(f3, f4, Xe.pure.setcc(148, 3), Xe.pure.store_slot(ctx, a, 3))))
  +bs1 = Xe.pure.bs(f1, Xe.pure.load_slot(ctx, a, 3))
  +bs2 = Xe.pure.bs(f2, Xe.pure.test_sz(is64, 3))
  +bs3 = Xe.pure.bs(f3, Xe.pure.setcc(148, 3))
  +bs4 = Xe.pure.bs(f4, Xe.pure.store_slot(ctx, a, 3))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.eqz(is64, ctx, d, o), Xe.pure.eqz(is64, ctx, d)),
    K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))),
    K.app(Word(8n), bs1, K.app(Word(8n), K.app(Word(8n), bs2, bs3), bs4)),
    Equal.trans(Bs(),
      Xe.pure.bs(o => Ob.Emit.eqz(is64, ctx, d, o), Xe.pure.eqz(is64, ctx, d)),
      Xe.pure.bs(fb, pb),
      K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))),
      pure.if.f(U32.is_lt(a, 8), fa, fb, pa, pb, hge),
      pure.bs.then4_nested(f1, f2, f3, f4, Xe.pure.load_slot(ctx, a, 3), Xe.pure.test_sz(is64, 3), Xe.pure.setcc(148, 3), Xe.pure.store_slot(ctx, a, 3))),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs1, z),
      K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4)), K.app(Word(8n), K.app(Word(8n), bs2, bs3), bs4),
      Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), bs2, bs3), bs4), K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4)), K.app.assoc(Word(8n), bs2, bs3, bs4))))

def unstep.eqz64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +wa: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +eva: {XE.Regs.get(rs, dst) == wa : Word(64n)}, +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(133, dst, dst, o), Xe.pure.rr64(133, dst, dst)),
                                   Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))),
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  UnStep(e, rs, xbytes, bits, rsp, rbp, dst,
    K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(133, dst, dst, o), Xe.pure.rr64(133, dst, dst)),
                    Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))),
    St.Val64(Ex.Wasm.bool(Sd.Word.is_zero(64n, wa)))):
  +bs1 = Xe.pure.bs(o => Ob.X.rr64(133, dst, dst, o), Xe.pure.rr64(133, dst, dst))
  +bs2 = Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))
  +bs_all = K.app(Word(8n), bs1, bs2)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +sp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc1 = p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +hc2_0 = p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +fl = XW.Flags.logic(64n, wa)
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set_flags(rs1_r, fl)
  +hst1 = step.alu64.f(e, rs, xbytes, bits, 133, XS.AluOp.test{}, dst, dst, wa, fl, dec.op.test,
    (%Equal.sym(Word(64n), XE.Regs.get(rs, dst), wa, eva) : {XE.Alu.eval64(XS.AluOp.test{}, _, _) == XE.AluRes{wa, fl, False{}} : XE.AluRes};
     %Equal.sym(Word(64n), Word.and(64n, wa, wa), wa, word.and.self(64n, wa)) : {XE.AluRes{wa, XW.Flags.logic(64n, _), False{}} == XE.AluRes{wa, fl, False{}} : XE.AluRes}; {==}),
    hd, hd, cs, hc1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set_flags(rs1_r, fl), Mc.regs.rip.set_rip(rs, rip1))
  +hst2 = Mc.step.setcc(e, rs1, xbytes, bits, 148, XW.Cond.e{}, dst, hd, dec.setcc.e, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_0))
  +r11v = Mc.setcc.r11(XE.Regs.get(rs1, 11), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)))
  +rs2_a = XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)))
  +rs2_b = XE.Regs.set(rs2_a, 11, r11v)
  +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(8n))
  +rs2_c = XE.Regs.set_rip(rs2_b, rip2)
  +rs2 = XE.Regs.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))))
  +efl1 = regs.flags.set_flags(rs1_r, fl)
  +hp1 = pinned.set_flags(rs1_r, rsp, rbp, fl, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp))
  +hp2 = Iv.pinned.set_reg_other(rs2_c, rsp, rbp, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))),
    Iv.pinned.set_rip(rs2_b, rsp, rbp, rip2,
      pinned.set_scratch(rs2_a, rsp, rbp, 11, r11v, Iv.pinned.set_rip(rs1, rsp, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), hp1), Inr{{==}})),
    hd, hne4, hne5, hne12, hne13, hne14, hne15)
  +elen: {List.length(&2, Word(8n), bs_all) == 11n : Nat} = list.len.kapp(Word(8n), bs1, bs2)
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 11n, elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
       Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_c), rip2,
         St.regs.rip.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd), Mc.regs.rip.set_rip(rs2_b, rip2)),
       Equal.trans(Word(64n), rip2, Word.add(64n, rip1, XW.U64.from_nat(8n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs1), rip1, erip1),
         Mc.add.rip.assoc(XE.Regs.rip(rs), 3n, 8n))))
  +hget: {XE.Regs.get(rs2, dst) == St.Val64(Ex.Wasm.bool(Sd.Word.is_zero(64n, wa))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), St.Val64(Ex.Wasm.bool(Sd.Word.is_zero(64n, wa))),
      St.regs.get.set.eq(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd),
      (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl, efl1) : {XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, _)) == St.Val64(Ex.Wasm.bool(Sd.Word.is_zero(64n, wa))) : Word(64n)};
       setcc.val64(Sd.Word.is_zero(64n, wa))))
  +hslots_c = slot_regs_eq.set_rip(rs, rs2_b, rip2,
    slot_regs_eq.set_reserved(rs, rs2_a, 11, r11v, {==}, {==},
      slot_regs_eq.set_rip(rs, rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)),
        slot_regs_eq.set_flags(rs, rs1_r, fl, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs))))))
  (3n, (rs2, ({==}, ({==}, (XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hst1, hst2),
    (erip2, (hp2, (hget, slot_regs_ex.of_set(rs, rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd, hslots_c)))))))))

def unstep.eqz32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +xa: Word(32n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +eva: {XE.Regs.get(rs, dst) == Sd.Word.pad(32n, 32n, xa) : Word(64n)}, +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, dst, dst, o), Xe.pure.rr32(133, dst, dst)),
                                   Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))),
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  UnStep(e, rs, xbytes, bits, rsp, rbp, dst,
    K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, dst, dst, o), Xe.pure.rr32(133, dst, dst)),
                    Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))),
    St.Val64(Ex.Wasm.bool(U32.is_zero(U32{xa})))):
  +bs1 = Xe.pure.bs(o => Ob.X.rr32(133, dst, dst, o), Xe.pure.rr32(133, dst, dst))
  +bs2 = Xe.pure.bs(o => Ob.X.setcc(148, dst, o), Xe.pure.setcc(148, dst))
  +bs_all = K.app(Word(8n), bs1, bs2)
  +l1 = List.length(&2, Word(8n), bs1)
  +l1_raw = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(dst)), 2n)
  +el1 = len.rr32(133, dst, dst)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l1))
  +rip1_raw = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l1_raw))
  +sp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc1 = p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +hc2_0 = p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +fl = XW.Flags.logic(32n, xa)
  +rs1_r = XE.Regs.set_rip(rs, rip1_raw)
  +rs1 = XE.Regs.set_flags(rs1_r, fl)
  +hst1 = step.alu32.f(e, rs, xbytes, bits, 133, XS.AluOp.test{}, dst, dst, Sd.Word.pad(32n, 32n, xa), fl, dec.op.test, {==},
    (%Equal.sym(Word(64n), XE.Regs.get(rs, dst), Sd.Word.pad(32n, 32n, xa), eva) : {XE.Alu.eval32(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, xa), fl, False{}} : XE.AluRes};
     %Equal.sym(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, xa)), xa, lo32.pad32(xa)) : {XE.Alu.eval32.go(XS.AluOp.test{}, _, _) == XE.AluRes{Sd.Word.pad(32n, 32n, xa), fl, False{}} : XE.AluRes};
     %Equal.sym(Word(32n), Word.and(32n, xa, xa), xa, word.and.self(32n, xa)) : {XE.AluRes{Sd.Word.pad(32n, 32n, xa), XW.Flags.logic(32n, _), False{}} == XE.AluRes{Sd.Word.pad(32n, 32n, xa), fl, False{}} : XE.AluRes}; {==}),
    hd, hd, cs, hc1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1_raw, rip1,
      Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1_raw, St.regs.rip.set_flags(rs1_r, fl), Mc.regs.rip.set_rip(rs, rip1_raw)),
      Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), l1_raw, l1, Equal.sym(Nat, l1, l1_raw, el1)))
  +hst2 = Mc.step.setcc(e, rs1, xbytes, bits, 148, XW.Cond.e{}, dst, hd, dec.setcc.e, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_0))
  +r11v = Mc.setcc.r11(XE.Regs.get(rs1, 11), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)))
  +rs2_a = XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)))
  +rs2_b = XE.Regs.set(rs2_a, 11, r11v)
  +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(8n))
  +rs2_c = XE.Regs.set_rip(rs2_b, rip2)
  +rs2 = XE.Regs.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))))
  +efl1 = regs.flags.set_flags(rs1_r, fl)
  +hp1 = pinned.set_flags(rs1_r, rsp, rbp, fl, Iv.pinned.set_rip(rs, rsp, rbp, rip1_raw, hp))
  +hp2 = Iv.pinned.set_reg_other(rs2_c, rsp, rbp, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))),
    Iv.pinned.set_rip(rs2_b, rsp, rbp, rip2,
      pinned.set_scratch(rs2_a, rsp, rbp, 11, r11v, Iv.pinned.set_rip(rs1, rsp, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), hp1), Inr{{==}})),
    hd, hne4, hne5, hne12, hne13, hne14, hne15)
  +elen: {List.length(&2, Word(8n), bs_all) == Nat.add(l1, 8n) : Nat} = list.len.kapp(Word(8n), bs1, bs2)
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(l1, 8n), elen) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(l1, 8n))),
       Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_c), rip2,
         St.regs.rip.set(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd), Mc.regs.rip.set_rip(rs2_b, rip2)),
       Equal.trans(Word(64n), rip2, Word.add(64n, rip1, XW.U64.from_nat(8n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(l1, 8n))),
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs1), rip1, erip1),
         Mc.add.rip.assoc(XE.Regs.rip(rs), l1, 8n))))
  +hget: {XE.Regs.get(rs2, dst) == St.Val64(Ex.Wasm.bool(U32.is_zero(U32{xa}))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, dst), XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), St.Val64(Ex.Wasm.bool(U32.is_zero(U32{xa}))),
      St.regs.get.set.eq(rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd),
      (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), fl, efl1) : {XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, _)) == St.Val64(Ex.Wasm.bool(U32.is_zero(U32{xa}))) : Word(64n)};
       setcc.val64(Sd.Word.is_zero(32n, xa))))
  +hslots_c = slot_regs_eq.set_rip(rs, rs2_b, rip2,
    slot_regs_eq.set_reserved(rs, rs2_a, 11, r11v, {==}, {==},
      slot_regs_eq.set_rip(rs, rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)),
        slot_regs_eq.set_flags(rs, rs1_r, fl, slot_regs_eq.set_rip(rs, rs, rip1_raw, slot_regs_eq.refl(rs))))))
  (3n, (rs2, ({==}, ({==}, (XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hst1, hst2),
    (erip2, (hp2, (hget, slot_regs_ex.of_set(rs, rs2_c, dst, XE.Exec.setcc.byte(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1))), hd, hslots_c)))))))))

def step.emit.eqz64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d)), Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, wa)), rest}):
  step.un1(e, rs, xbytes, bits, ctx, d, 3, Inl{{==}}, rsp, rbp, Sx.Wasm.Value.i64{wa}, Ex.Wasm.bool(Sd.Word.is_zero(64n, wa)), rest,
    +r => K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(133, r, r, o), Xe.pure.rr64(133, r, r)), Xe.pure.bs(o => Ob.X.setcc(148, r, o), Xe.pure.setcc(148, r))),
    Xe.pure.bs(o => Ob.Emit.eqz(True{}, ctx, d, o), Xe.pure.eqz(True{}, ctx, d)),
    hlt => pure.eqz.t(True{}, ctx, d, hlt), hge => pure.eqz.f(True{}, ctx, d, hge),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => eva => hp0 => hc0 =>
      unstep.eqz64(e, rs0, xbytes, bits, rsp, rbp, dst, wa, hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, hp0, cs, hc0))

def step.emit.eqz32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +xa: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa}}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d)), Con{Ex.Wasm.bool(U32.is_zero(U32{xa})), rest}):
  step.un1(e, rs, xbytes, bits, ctx, d, 3, Inl{{==}}, rsp, rbp, Sx.Wasm.Value.i32{U32{xa}}, Ex.Wasm.bool(U32.is_zero(U32{xa})), rest,
    +r => K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, r, r, o), Xe.pure.rr32(133, r, r)), Xe.pure.bs(o => Ob.X.setcc(148, r, o), Xe.pure.setcc(148, r))),
    Xe.pure.bs(o => Ob.Emit.eqz(False{}, ctx, d, o), Xe.pure.eqz(False{}, ctx, d)),
    hlt => pure.eqz.t(False{}, ctx, d, hlt), hge => pure.eqz.f(False{}, ctx, d, hge),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => eva => hp0 => hc0 =>
      unstep.eqz32(e, rs0, xbytes, bits, rsp, rbp, dst, xa, hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, hp0, cs, hc0))

def pure.wrap.t(+ctx: Ob.Ctx, +d: U32, hlt: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)) ==
   Xe.pure.bs(o => Ob.X.mov32(Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)), o), Xe.pure.mov32(Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -fb: Ob.Out -> Ob.Out = o1 => Ob.Store.slot(ctx, a, 11, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o1)))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.Store.slot(ctx, a, 11, Ob.X.mov32(11, 11, o)), Xe.pure.load_slot(ctx, a, 11),
      Xe.pure.then(o => Ob.X.mov32(11, 11, o), o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.mov32(11, 11), Xe.pure.store_slot(ctx, a, 11)))
  pure.if.t(U32.is_lt(a, 8), o1 => Ob.X.mov32(ra, ra, o1), fb, Xe.pure.mov32(ra, ra), pb, hlt)

def pure.wrap.f(+ctx: Ob.Ctx, +d: U32, hge: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11)),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.store_slot(ctx, U32.sub(d, 1), 11)))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -f1: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, a, 11, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.mov32(11, 11, o)
  -f3: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, a, 11, o)
  -fb: Ob.Out -> Ob.Out = o => f3(f2(f1(o)))
  -pb: Xe.Pure(fb) = Xe.pure.then(f1, o => f3(f2(o)), Xe.pure.load_slot(ctx, a, 11), Xe.pure.then(f2, f3, Xe.pure.mov32(11, 11), Xe.pure.store_slot(ctx, a, 11)))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)),
    Xe.pure.bs(fb, pb),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.load_slot(ctx, a, 11)), K.app(Word(8n), Xe.pure.bs(f2, Xe.pure.mov32(11, 11)), Xe.pure.bs(f3, Xe.pure.store_slot(ctx, a, 11)))),
    pure.if.f(U32.is_lt(a, 8), o1 => Ob.X.mov32(ra, ra, o1), fb, Xe.pure.mov32(ra, ra), pb, hge),
    pure.bs.then3_nested(f1, f2, f3, Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.store_slot(ctx, a, 11)))

def unstep.mov32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +wa: Word(64n), +wres: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +eva: {XE.Regs.get(rs, dst) == wa : Word(64n)}, +ew: {XW.U64.zext32(wa) == wres : Word(64n)},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(dst, dst, o), Xe.pure.mov32(dst, dst)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  UnStep(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.mov32(dst, dst, o), Xe.pure.mov32(dst, dst)), wres):
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(dst)), 2n)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set(rs1_r, dst, XW.U64.zext32(XE.Regs.get(rs, dst)))
  +el = len.rr32(137, dst, dst)
  (1n, (rs1, ({==}, ({==},
    (Mc.step.mov32(e, rs, xbytes, bits, dst, dst, hd, hd, cs, hc),
     (Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov32(dst, dst, o), Xe.pure.mov32(dst, dst))))),
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, dst, XW.U64.zext32(XE.Regs.get(rs, dst)), hd), Mc.regs.rip.set_rip(rs, rip1)),
        Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), len, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov32(dst, dst, o), Xe.pure.mov32(dst, dst))), Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.mov32(dst, dst, o), Xe.pure.mov32(dst, dst))), len, el))),
      (Iv.pinned.set_reg_other(rs1_r, rsp, rbp, dst, XW.U64.zext32(XE.Regs.get(rs, dst)), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), hd, hne4, hne5, hne12, hne13, hne14, hne15),
       (Equal.trans(Word(64n), XE.Regs.get(rs1, dst), XW.U64.zext32(XE.Regs.get(rs, dst)), wres, St.regs.get.set.eq(rs1_r, dst, XW.U64.zext32(XE.Regs.get(rs, dst)), hd),
          Equal.trans(Word(64n), XW.U64.zext32(XE.Regs.get(rs, dst)), XW.U64.zext32(wa), wres, Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs, dst), wa, eva), ew)),
        slot_regs_ex.of_set(rs, rs1_r, dst, XW.U64.zext32(XE.Regs.get(rs, dst)), hd, slot_regs_eq.set_rip(rs, rs, rip1, slot_regs_eq.refl(rs)))))))))))

def step.emit.wrap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +wa: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{wa}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, wa)}}, rest}):
  step.un1(e, rs, xbytes, bits, ctx, d, 11, Inr{{==}}, rsp, rbp, Sx.Wasm.Value.i64{wa}, Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, wa)}}, rest,
    +r => Xe.pure.bs(o => Ob.X.mov32(r, r, o), Xe.pure.mov32(r, r)),
    Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)),
    hlt => pure.wrap.t(ctx, d, hlt), hge => pure.wrap.f(ctx, d, hge),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => eva => hp0 => hc0 =>
      unstep.mov32(e, rs0, xbytes, bits, rsp, rbp, dst, wa, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, wa)), hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, {==}, hp0, cs, hc0))

def step.emit.extend(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +xa: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa}}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)), Con{Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, xa)}, rest}):
  step.un1(e, rs, xbytes, bits, ctx, d, 11, Inr{{==}}, rsp, rbp, Sx.Wasm.Value.i32{U32{xa}}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, xa)}, rest,
    +r => Xe.pure.bs(o => Ob.X.mov32(r, r, o), Xe.pure.mov32(r, r)),
    Xe.pure.bs(o => Ob.Emit.wrap(ctx, d, o), Xe.pure.wrap(ctx, d)),
    hlt => pure.wrap.t(ctx, d, hlt), hge => pure.wrap.f(ctx, d, hge),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => eva => hp0 => hc0 =>
      unstep.mov32(e, rs0, xbytes, bits, rsp, rbp, dst, Sd.Word.pad(32n, 32n, xa), Sd.Word.pad(32n, 32n, xa), hd, hne4, hne5, hne12, hne13, hne14, hne15, eva, zext32.pad32(xa), hp0, cs, hc0))

def pure.extend_s.t(+ctx: Ob.Ctx, +d: U32, hlt: {U32.is_lt(U32.sub(d, 1), 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)) ==
   Xe.pure.bs(o => Ob.X.movsxd(Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)), o), Xe.pure.movsxd(Ob.Slot.reg(U32.sub(d, 1)), Ob.Slot.reg(U32.sub(d, 1)))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -fb: Ob.Out -> Ob.Out = o1 => Ob.Store.slot(ctx, a, 11, Ob.X.movsxd(11, 11, Ob.Load.slot(ctx, a, 11, o1)))
  -pb: Xe.Pure(fb) =
    Xe.pure.then(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.Store.slot(ctx, a, 11, Ob.X.movsxd(11, 11, o)), Xe.pure.load_slot(ctx, a, 11),
      Xe.pure.then(o => Ob.X.movsxd(11, 11, o), o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.movsxd(11, 11), Xe.pure.store_slot(ctx, a, 11)))
  pure.if.t(U32.is_lt(a, 8), o1 => Ob.X.movsxd(ra, ra, o1), fb, Xe.pure.movsxd(ra, ra), pb, hlt)

def pure.extend_s.f(+ctx: Ob.Ctx, +d: U32, hge: {U32.is_lt(U32.sub(d, 1), 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.load_slot(ctx, U32.sub(d, 1), 11)),
   K.app(Word(8n), Xe.pure.bs(o => Ob.X.movsxd(11, 11, o), Xe.pure.movsxd(11, 11)),
                   Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d, 1), 11, o), Xe.pure.store_slot(ctx, U32.sub(d, 1), 11)))) : Bs()}:
  +a = U32.sub(d, 1)
  +ra = Ob.Slot.reg(a)
  -f1: Ob.Out -> Ob.Out = o => Ob.Load.slot(ctx, a, 11, o)
  -f2: Ob.Out -> Ob.Out = o => Ob.X.movsxd(11, 11, o)
  -f3: Ob.Out -> Ob.Out = o => Ob.Store.slot(ctx, a, 11, o)
  -fb: Ob.Out -> Ob.Out = o => f3(f2(f1(o)))
  -pb: Xe.Pure(fb) = Xe.pure.then(f1, o => f3(f2(o)), Xe.pure.load_slot(ctx, a, 11), Xe.pure.then(f2, f3, Xe.pure.movsxd(11, 11), Xe.pure.store_slot(ctx, a, 11)))
  Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)),
    Xe.pure.bs(fb, pb),
    K.app(Word(8n), Xe.pure.bs(f1, Xe.pure.load_slot(ctx, a, 11)), K.app(Word(8n), Xe.pure.bs(f2, Xe.pure.movsxd(11, 11)), Xe.pure.bs(f3, Xe.pure.store_slot(ctx, a, 11)))),
    pure.if.f(U32.is_lt(a, 8), o1 => Ob.X.movsxd(ra, ra, o1), fb, Xe.pure.movsxd(ra, ra), pb, hge),
    pure.bs.then3_nested(f1, f2, f3, Xe.pure.load_slot(ctx, a, 11), Xe.pure.movsxd(11, 11), Xe.pure.store_slot(ctx, a, 11)))

def step.emit.extend_s(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +xa: Word(32n), +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx), +hsf: SpillsFit(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{U32{xa}}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)), Con{Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, True{}, xa)}, rest}):
  step.un1(e, rs, xbytes, bits, ctx, d, 11, Inr{{==}}, rsp, rbp, Sx.Wasm.Value.i32{U32{xa}}, Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, True{}, xa)}, rest,
    +r => Xe.pure.bs(o => Ob.X.movsxd(r, r, o), Xe.pure.movsxd(r, r)),
    Xe.pure.bs(o => Ob.Emit.extend_s(ctx, d, o), Xe.pure.extend_s(ctx, d)),
    hlt => pure.extend_s.t(ctx, d, hlt), hge => pure.extend_s.f(ctx, d, hge),
    hd_len, hfs, hsf, hp, hstk, cs, hc,
    +rs0 => +dst => +hd => hne4 => hne5 => hne12 => hne13 => hne14 => hne15 => eva => hp0 => hc0 =>
      +rip1 = Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(3n))
      +rs1_r = XE.Regs.set_rip(rs0, rip1)
      +rs1 = XE.Regs.set(rs1_r, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))))
      (1n, (rs1, ({==}, ({==},
        (Mc.step.movsxd(e, rs0, xbytes, bits, dst, dst, hd, hd, cs, hc0),
         (Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))), hd), Mc.regs.rip.set_rip(rs0, rip1)),
          (Iv.pinned.set_reg_other(rs1_r, rsp, rbp, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))), Iv.pinned.set_rip(rs0, rsp, rbp, rip1, hp0), hd, hne4, hne5, hne12, hne13, hne14, hne15),
           (Equal.trans(Word(64n), XE.Regs.get(rs1, dst), XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))), Sd.Word.extend(32n, 32n, True{}, xa),
              St.regs.get.set.eq(rs1_r, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))), hd),
              (%Equal.sym(Word(64n), XE.Regs.get(rs0, dst), Sd.Word.pad(32n, 32n, xa), eva) : {XW.U64.sext32(XW.U64.lo32(_)) == Sd.Word.extend(32n, 32n, True{}, xa) : Word(64n)};
               Equal.cong(Word(32n), Word(64n), z => XW.U64.sext32(z), XW.U64.lo32(Sd.Word.pad(32n, 32n, xa)), xa, lo32.pad32(xa)))),
            slot_regs_ex.of_set(rs0, rs1_r, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs0, dst))), hd, slot_regs_eq.set_rip(rs0, rs0, rip1, slot_regs_eq.refl(rs0))))))))))))

# Unreachable and Return
def step.op.unreachable(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.op(Em.Opcode.unreachable{}, ctx, d, o), Xe.pure.op(Em.Opcode.unreachable{}, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpTrap(e, rs, xbytes, bits):
  (0n, (Mc.StateOf(e, rs, xbytes, bits), ({==}, ({==}, Mc.step.ud2(e, rs, xbytes, bits, cs, hc)))))

def pinned.set_rbp(+rs: XE.Regs, +rsp: Word(64n), +rbp0: Word(64n), +rbp1: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp0)) ->
  Iv.PinnedRegs(XE.Regs.set(rs, 5, rbp1), rsp, rbp1):
  (e4, (_, (e12, (e13, (e14, e15))))) = hp
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 5, rbp1), 4), XE.Regs.get(rs, 4), rsp, St.regs.get.set.ne(rs, 5, 4, rbp1, {==}, {==}, {==}), e4),
  (St.regs.get.set.eq(rs, 5, rbp1, {==}),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 5, rbp1), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set.ne(rs, 5, 12, rbp1, {==}, {==}, {==}), e12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 5, rbp1), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set.ne(rs, 5, 13, rbp1, {==}, {==}, {==}), e13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 5, rbp1), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set.ne(rs, 5, 14, rbp1, {==}, {==}, {==}), e14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 5, rbp1), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set.ne(rs, 5, 15, rbp1, {==}, {==}, {==}), e15))))))

def step.op.return(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +v: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: FrameStack(rbp, rsp, ctx),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{v, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.op(Em.Opcode.return{}, ctx, d, o), Xe.pure.op(Em.Opcode.return{}, ctx, d)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  OpRet(e, rs, xbytes, bits, rbp, v):
  (_, (+hhi, (+hle, _))) = hfs
  +n = List.length(&2, Sx.Wasm.Value, rest)
  +a = U32.sub(d, 1)
  +s1 = u32.sub1.nat(d, n, hd_len)
  +ef_a = p2.fst({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool},
    p2.snd({U32.to_nat(a) == n : Nat}, K.P2({U32.from_nat(n) == a : U32}, {U32.is_lt(a, d) == True{} : Bool}), s1))
  +hv0 = p2.fst({Iv.SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(n)) == St.Val64(v) : Word(64n)}, Iv.StackRel(rs, xbytes, rbp, ctx, rest), hstk)
  +bs_all = Xe.pure.bs(o => Ob.Emit.op(Em.Opcode.return{}, ctx, d, o), Xe.pure.op(Em.Opcode.return{}, ctx, d))
  +bs_la = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 0, o), Xe.pure.load_slot(ctx, a, 0))
  +bs_ep = Xe.pure.bs(o => Ob.X.epilogue(o), Xe.pure.epilogue())
  +ebs = pure.bs.then2_nested(o => Ob.Load.slot(ctx, a, 0, o), o => Ob.X.epilogue(o), Xe.pure.load_slot(ctx, a, 0), Xe.pure.epilogue())
  +l_la = List.length(&2, Word(8n), bs_la)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(l_la))
  +sp = code_span.app(bs_all, bs_la, bs_ep, ebs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_la = p2.fst(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs_ep, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +hc_ep = p2.snd(Mc.CodeSpan(bs_la, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs_ep, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp)
  +erbp0 = pinned.rbp(rs, rsp, rbp, hp)
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set(rs1_r, 0, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a))
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 0, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), {==}), Mc.regs.rip.set_rip(rs, rip1))
  +hp1 = Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 0, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +erbp1 = pinned.rbp(rs1, rsp, rbp, hp1)
  +ev0: {XE.Regs.get(rs1, 0) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 0), Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), St.Val64(v),
      St.regs.get.set.eq(rs1_r, 0, Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a), {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {Iv.SlotVal(rs, xbytes, _, ctx, a) == St.Val64(v) : Word(64n)};
       %ef_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(v) : Word(64n)}; hv0))
  +hr0: Iv.StackRange(rbp) =
    (u32.le.to_ge(St.Hi(rbp), 28672, u32.le.trans(28672, 28681, St.Hi(rbp), {==}, u32.ge.to_le(St.Hi(rbp), 28681, hhi))), hle)
  +hcan0: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs1, 5), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     vmas.can.stack(e, rbp, 8, True{}, False{}, hr0, {==}))
  +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, XE.Regs.get(rs1, 5), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, erbp1) : {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, _, XW.U64.from_nat(8n)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     vmas.can.stack(e, Word.add(64n, rbp, XW.U64.from_nat(8n)), 8, True{}, False{}, hr8, {==}))
  +hst2 = Mc.step.epilogue(e, rs1, xbytes, bits, hcan0, hcan1, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_ep, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_ep))
  +rb1 = XE.Regs.get(rs1, 5)
  +ra_a = XE.Regs.set(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), 4, rb1)
  +ra_b1 = XE.Regs.set(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 4, Word.add(64n, rb1, XW.U64.from_nat(8n)))
  +ra_b = XE.Regs.set(ra_b1, 5, St.Bytes.load64(xbytes, rb1))
  +ra_c = XE.Regs.set(XE.Regs.set_rip(ra_b, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))), 4, Word.add(64n, Word.add(64n, rb1, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)))
  +rs2 = XE.Regs.set_rip(ra_c, St.Bytes.load64(xbytes, Word.add(64n, rb1, XW.U64.from_nat(8n))))
  +hp_a = pinned.set_rsp(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), rsp, rb1, rbp, Iv.pinned.set_rip(rs1, rsp, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n)), hp1))
  +hp_b1 = pinned.set_rsp(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), rb1, Word.add(64n, rb1, XW.U64.from_nat(8n)), rbp, Iv.pinned.set_rip(ra_a, rb1, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), hp_a))
  +hp_b2 = pinned.set_rbp(ra_b1, Word.add(64n, rb1, XW.U64.from_nat(8n)), rbp, St.Bytes.load64(xbytes, rb1), hp_b1)
  +hp2_raw = Iv.pinned.set_rip(ra_c, Word.add(64n, Word.add(64n, rb1, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, rb1), St.Bytes.load64(xbytes, Word.add(64n, rb1, XW.U64.from_nat(8n))),
    pinned.set_rsp(XE.Regs.set_rip(ra_b, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))), Word.add(64n, rb1, XW.U64.from_nat(8n)), Word.add(64n, Word.add(64n, rb1, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, rb1),
      Iv.pinned.set_rip(ra_b, Word.add(64n, rb1, XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, rb1), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n)), hp_b2)))
  +hp2: Iv.PinnedRegs(rs2, Word.add(64n, Word.add(64n, rbp, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, rbp)) =
    (%erbp1 : Iv.PinnedRegs(rs2, Word.add(64n, Word.add(64n, _, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), St.Bytes.load64(xbytes, _)); hp2_raw)
  +erax2: {XE.Regs.get(rs2, 0) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(ra_c, 0), St.Val64(v), St.regs.get.set_rip(ra_c, 0, St.Bytes.load64(xbytes, Word.add(64n, rb1, XW.U64.from_nat(8n)))),
      Equal.trans(Word(64n), XE.Regs.get(ra_c, 0), XE.Regs.get(XE.Regs.set_rip(ra_b, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))), 0), St.Val64(v), St.regs.get.set.ne(XE.Regs.set_rip(ra_b, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))), 4, 0, Word.add(64n, Word.add(64n, rb1, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(ra_b, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))), 0), XE.Regs.get(ra_b, 0), St.Val64(v), St.regs.get.set_rip(ra_b, 0, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))),
          Equal.trans(Word(64n), XE.Regs.get(ra_b, 0), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 4, Word.add(64n, rb1, XW.U64.from_nat(8n))), 0), St.Val64(v),
            St.regs.get.set.ne(XE.Regs.set(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 4, Word.add(64n, rb1, XW.U64.from_nat(8n))), 5, 0, St.Bytes.load64(xbytes, rb1), {==}, {==}, {==}),
            Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 4, Word.add(64n, rb1, XW.U64.from_nat(8n))), 0), XE.Regs.get(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 0), St.Val64(v),
              St.regs.get.set.ne(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 4, 0, Word.add(64n, rb1, XW.U64.from_nat(8n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(ra_a, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))), 0), XE.Regs.get(ra_a, 0), St.Val64(v), St.regs.get.set_rip(ra_a, 0, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))),
                Equal.trans(Word(64n), XE.Regs.get(ra_a, 0), XE.Regs.get(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), 0), St.Val64(v), St.regs.get.set.ne(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), 4, 0, rb1, {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), 0), XE.Regs.get(rs1, 0), St.Val64(v), St.regs.get.set_rip(rs1, 0, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))), ev0))))))))
  +erip2: {XE.Regs.rip(rs2) == St.Bytes.load64(xbytes, Word.add(64n, rbp, XW.U64.from_nat(8n))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), St.Bytes.load64(xbytes, Word.add(64n, rb1, XW.U64.from_nat(8n))), St.Bytes.load64(xbytes, Word.add(64n, rbp, XW.U64.from_nat(8n))),
      Mc.regs.rip.set_rip(ra_c, St.Bytes.load64(xbytes, Word.add(64n, rb1, XW.U64.from_nat(8n)))),
      Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xbytes, Word.add(64n, z, XW.U64.from_nat(8n))), rb1, rbp, erbp1))
  use_load(e, rs, xbytes, bits, ctx, a, 0, OpRet(e, rs, xbytes, bits, rbp, v),
    step.load_slot(e, rs, xbytes, bits, ctx, a, 0, {==}, {==}, {==},
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle),
      cs, hc_la),
    +k1 => hk1 => hst1 =>
      (Nat.add(k1, 3n), (rs2,
        ((%Equal.sym(Nat, Nat.add(k1, 3n), Nat.add(3n, k1), K.add.comm(k1, 3n)) : {Nat.is_ge(_, 3n) == True{} : Bool}; nat.ge0(k1)),
         (nat.le.add(k1, 2n, 3n, 3n, hk1, {==}),
          (XSt.steps.trans(k1, 3n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n)), rs2, xbytes, bits), hst1, hst2),
           (erax2, (erip2, hp2))))))))

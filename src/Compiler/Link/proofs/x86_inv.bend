# Link: X86 machine state invariants for EmitVM <-> X86 simulation
# =================================================================
#
# Pure bit-vector proofs of:
# - StackRange VMA coverage up to XE.Stack.rsp() (vmas.can.stack_ok)
# - Aligned8 arithmetic & Hi-band disjointness (Code=0, Data=256, Heap=512, Flat=514, Stack>=28672)
# - MemBytes 64-bit & 8-bit load/store correspondence with Wasm.Mem.load / Wasm.Mem.store
# - SlotAddr / Neg8 / sext32 correspondence with Object/impl.bend
# - GlobRel, FnTable, LocalsRel, StackRel, FrameRel, and RunInv.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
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
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/elf_num.bend as EN
import ../../shared/x86/elf.bend as El
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./laid_bytes.bend as Lb
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. StackRange VMA coverage up to XE.Stack.rsp()
# ------------------------------------------------

def StackRange(a: Word(64n)) -> Data:
  K.P2({U32.is_ge(St.Hi(a), 28672) == True{} : Bool}, {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool})

def seq.le.hi(c1: Cmp, c2: Cmp, h: {Cmp.is_le(W.seq(c1, c2)) == True{} : Bool}) -> {Cmp.is_le(c1) == True{} : Bool}:
  match c1:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

def stack_hi.le_32767(+a: Word(64n), h: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool}) ->
  {U32.is_le(St.Hi(a), 32767) == True{} : Bool}:
  +h1: {Cmp.is_le(W.seq(U32.cmp(St.Hi(a), 32767), U32.cmp(St.Lo(a), 4294962960))) == True{} : Bool} =
    (%XMm.w64.cmp.hi(a, XEl.Stack.rsp()) : {Cmp.is_le(_) == True{} : Bool}; h)
  seq.le.hi(U32.cmp(St.Hi(a), 32767), U32.cmp(St.Lo(a), 4294962960), h1)

def stack_eq_32767.lo(+a: Word(64n), h: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  heq: {St.Hi(a) == 32767 : U32}) -> {U32.is_le(St.Lo(a), 4294962960) == True{} : Bool}:
  +h1: {Cmp.is_le(W.seq(U32.cmp(St.Hi(a), 32767), U32.cmp(St.Lo(a), 4294962960))) == True{} : Bool} =
    (%XMm.w64.cmp.hi(a, XEl.Stack.rsp()) : {Cmp.is_le(_) == True{} : Bool}; h)
  %heq : {Cmp.is_le(W.seq(U32.cmp(_, 32767), U32.cmp(St.Lo(a), 4294962960))) == True{} : Bool}
  h1

def out.zero.f(n: Nat, w: Word(n)) -> {W.out(n, w, Word.zero(n), False{}, False{}) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: out.zero.f(p, t)
    case 1n++p WCon{True{}, +t}: out.zero.f(p, t)

def out.zero_not_full(n: Nat, w: Word(n), c: Bool, hnf: {N.full(n, w) == False{} : Bool}) ->
  {W.out(n, w, Word.zero(n), False{}, c) == False{} : Bool}:
  match n w c:
    case 0n WNil{} _: K.ft({c == False{} : Bool}, hnf)
    case 1n++p WCon{False{}, +t} False{}: out.zero.f(p, t)
    case 1n++p WCon{False{}, +t} True{}: out.zero.f(p, t)
    case 1n++p WCon{True{}, +t} False{}: out.zero.f(p, t)
    case 1n++p WCon{True{}, +t} True{}: out.zero_not_full(p, t, True{}, hnf)

def u32.le.low16_zero_carry(lo: U32, sz: U32,
  hlo: {U32.is_le(lo, 4294962960) == True{} : Bool}, hsz: {U32.is_le(sz, 16) == True{} : Bool}) ->
  {H.carry(lo, sz) == False{} : Bool}:
  match lo sz:
    case U32{+wl} U32{+ws}:
      +hl20 = Sd.Word.high(12n, 20n, wl)
      +hs20 = Sd.Word.high(12n, 20n, ws)
      +hzs: {hs20 == Word.zero(20n) : Word(20n)} =
        XMm.le_pad_zero(12n, 20n, ws, Sd.Word.low(12n, 20n, H.bits(16)), hsz)
      +hcmp: {Cmp.is_le(W.seq(Word.cmp(20n, hl20, Sd.Word.high(12n, 20n, H.bits(4294962960))),
              Word.cmp(12n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, H.bits(4294962960))))) == True{} : Bool} =
        (%W.cmp.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, H.bits(4294962960)), hl20, Sd.Word.high(12n, 20n, H.bits(4294962960))) : {Cmp.is_le(_) == True{} : Bool};
         %Equal.sym(Word(32n), Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), hl20), wl, W.cat.eta(12n, 20n, wl)) :
           {Cmp.is_le(Word.cmp(32n, _, H.bits(4294962960))) == True{} : Bool}; hlo)
      +hle20: {Cmp.is_le(Word.cmp(20n, hl20, Sd.Word.high(12n, 20n, H.bits(4294962960)))) == True{} : Bool} =
        seq.le.hi(Word.cmp(20n, hl20, Sd.Word.high(12n, 20n, H.bits(4294962960))),
          Word.cmp(12n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, H.bits(4294962960))), hcmp)
      +hlt_ones: {Cmp.is_lt(Word.cmp(20n, hl20, W.ones(20n))) == True{} : Bool} =
        XMm.cmp.trans.le_lt(20n, hl20, Sd.Word.high(12n, 20n, H.bits(4294962960)), W.ones(20n), hle20, {==})
      +hnf: {N.full(20n, hl20) == False{} : Bool} = XMm.word.lt_ones.not_full(20n, hl20, hlt_ones)
      %W.cat.eta(12n, 20n, wl) : {W.out(32n, _, ws, False{}, False{}) == False{} : Bool}
      %W.cat.eta(12n, 20n, ws) : {W.out(32n, Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), hl20), _, False{}, False{}) == False{} : Bool}
      %Equal.sym(Word(20n), hs20, Word.zero(20n), hzs) :
        {W.out(32n, Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), hl20), Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, ws), _), False{}, False{}) == False{} : Bool}
      Equal.trans(Bool,
        W.out(32n, Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), hl20), Sd.Word.cat(12n, 20n, Sd.Word.low(12n, 20n, ws), Word.zero(20n)), False{}, False{}),
        W.out(20n, hl20, Word.zero(20n), False{}, W.out(12n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, ws), False{}, False{})),
        False{},
        XMm.out.cat(12n, 20n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, ws), hl20, Word.zero(20n), False{}),
        out.zero_not_full(20n, hl20, W.out(12n, Sd.Word.low(12n, 20n, wl), Sd.Word.low(12n, 20n, ws), False{}, False{}), hnf))

def vmas.can.stack_eq32767(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: U32, +nr: Bool, +nw: Bool,
  +heq: {St.Hi(a) == 32767 : U32}, hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  hsz: {U32.is_le(sz, 16) == True{} : Bool}) ->
  {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  +hlo = stack_eq_32767.lo(a, hle, heq)
  +hnc = u32.le.low16_zero_carry(St.Lo(a), sz, hlo, hsz)
  +end = Word.add(64n, a, H.W64(0, sz))
  +e_end: {end == H.W64(32767, U32.add(St.Lo(a), sz)) : Word(64n)} =
    Equal.trans(Word(64n), end, H.W64(H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)), H.W64(32767, U32.add(St.Lo(a), sz)),
      XMm.stack.end_eq(a, sz),
      (%Equal.sym(U32, St.Hi(a), 32767, heq) : {H.W64(H.plus(_, 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)) == H.W64(32767, U32.add(St.Lo(a), sz)) : Word(64n)};
       %Equal.sym(Bool, H.carry(St.Lo(a), sz), False{}, hnc) : {H.W64(H.plus(32767, 0, _), U32.add(St.Lo(a), sz)) == H.W64(32767, U32.add(St.Lo(a), sz)) : Word(64n)}; {==}))
  +h_ge_a: {XW.U64.ge_u(end, a) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(32767, U32.add(St.Lo(a), sz)), e_end) : {XW.U64.ge_u(_, a) == True{} : Bool};
     %H.eta(a) : {XW.U64.ge_u(H.W64(32767, U32.add(St.Lo(a), sz)), _) == True{} : Bool};
     %Equal.sym(U32, St.Hi(a), 32767, heq) : {XW.U64.ge_u(H.W64(32767, U32.add(St.Lo(a), sz)), H.W64(_, St.Lo(a))) == True{} : Bool};
     XMm.u64.ge.same_hi(32767, U32.add(St.Lo(a), sz), St.Lo(a), XMm.u32.add.ge_l(St.Lo(a), sz, hnc)))
  +h_ge_base: {XW.U64.ge_u(a, H.W64(28672, 0)) == True{} : Bool} =
    (%H.eta(a) : {XW.U64.ge_u(_, H.W64(28672, 0)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(a), 32767, heq) : {XW.U64.ge_u(H.W64(_, St.Lo(a)), H.W64(28672, 0)) == True{} : Bool};
     XMm.u64.ge.hi(32767, St.Lo(a), 28672, {==}))
  +h_le_vend: {XW.U64.le_u(end, H.W64(32768, 0)) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(32767, U32.add(St.Lo(a), sz)), e_end) : {XW.U64.le_u(_, H.W64(32768, 0)) == True{} : Bool};
     XMm.u64.le.of_hi_lt(H.W64(32767, U32.add(St.Lo(a), sz)), H.W64(32768, 0),
       (%Equal.sym(U32, St.Hi(H.W64(32767, U32.add(St.Lo(a), sz))), 32767, H.hi.of(32767, U32.add(St.Lo(a), sz))) : {U32.is_lt(_, 32768) == True{} : Bool}; {==})))
  +h_cov: {XM.Vma.covers(El.Stack.vma(), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, XM.Vma.perm_ok(El.Stack.vma(), nr, nw, False{}), True{}, XMm.perm_ok.rw(nr, nw)) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(end, a), Bool.and(XW.U64.ge_u(a, H.W64(28672, 0)), XW.U64.le_u(end, H.W64(32768, 0))))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(end, a), True{}, h_ge_a) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(a, H.W64(28672, 0)), XW.U64.le_u(end, H.W64(32768, 0)))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(a, H.W64(28672, 0)), True{}, h_ge_base) :
      {Bool.and(_, XW.U64.le_u(end, H.W64(32768, 0))) == True{} : Bool};
     h_le_vend)
  XMm.vmas.can.of_base(batch, p0, p1, bss, lo, hi, a, H.W64(0, sz), nr, nw,
    Xm.vmas.can.tail(XM.Vma{St.Flat.va(), XMm.Shl16(p1), True{}, True{}, False{}},
      [XM.Vma{St.Heap.va(), XMm.Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
      Xm.vmas.can.tail(XM.Vma{St.Heap.va(), XMm.Shl16(p0), True{}, True{}, False{}},
        [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
        Xm.vmas.can.head(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{}, h_cov))))

def vmas.can.stack_ok.cmp(c: Cmp, +batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: U32, +nr: Bool, +nw: Bool,
  ec: {U32.cmp(St.Hi(a), 32767) == c : Cmp}, hge: {U32.is_ge(St.Hi(a), 28672) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool}, hsz: {U32.is_le(sz, 16) == True{} : Bool}) ->
  {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  match c:
    case LT{}:
      XMm.vmas.can.stack(batch, p0, p1, bss, lo, hi, a, sz, nr, nw, hge,
        (%Equal.sym(Cmp, U32.cmp(St.Hi(a), 32767), LT{}, ec) : {Cmp.is_lt(_) == True{} : Bool}; {==}))
    case EQ{}:
      vmas.can.stack_eq32767(batch, p0, p1, bss, lo, hi, a, sz, nr, nw, Q.eq.of(St.Hi(a), 32767, (%Equal.sym(Cmp, U32.cmp(St.Hi(a), 32767), EQ{}, ec) : {Cmp.is_eq(_) == True{} : Bool}; {==})), hle, hsz)
    case GT{}:
      +h32767 = stack_hi.le_32767(a, hle)
      K.ff({XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool},
        (%ec : {Cmp.is_le(_) == True{} : Bool}; h32767))

def vmas.can.stack_ok(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: U32, +nr: Bool, +nw: Bool,
  hr: StackRange(a), hsz: {U32.is_le(sz, 16) == True{} : Bool}) ->
  {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  (hge, hle) = hr
  vmas.can.stack_ok.cmp(U32.cmp(St.Hi(a), 32767), batch, p0, p1, bss, lo, hi, a, sz, nr, nw, {==}, hge, hle, hsz)

# 2. Aligned8 & Hi-band disjointness (frame separation across regions!)
# ---------------------------------------------------------------------

def aligned8.add_k.hi(a: Word(64n), ha: St.Aligned8(a), +k0: Bool, +k1: Bool, +k2: Bool) ->
  {St.Hi(Word.add(64n, a, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})) == St.Hi(a) : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}}:
      (e0, (e1, e2)) = ha
      +ea = {(%Equal.sym(Bool, a0, False{}, e0) : {WCon{_, WCon{a1, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)};
        %Equal.sym(Bool, a1, False{}, e1) : {WCon{False{}, WCon{_, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)};
        %Equal.sym(Bool, a2, False{}, e2) : {WCon{False{}, WCon{False{}, WCon{_, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)}; {==}) :
        {WCon{a0, WCon{a1, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)}}
      %Equal.sym(Word(64n), WCon{a0, WCon{a1, WCon{a2, at}}}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, ea) :
        {St.Hi(Word.add(64n, _, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})) == St.Hi(_) : U32}
      +e61 = St.aligned8.add.hi(at, k0, k1, k2)
      # high(32, 32, w) == high(29, 32, high(3, 61, w))!
      Equal.cong(Word(61n), U32, z => U32{Sd.Word.high(29n, 32n, z)},
        Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})),
        at, e61)

def hi_disj8.aligned(+a: Word(64n), +c: Word(64n), +ha: St.Aligned8(a),
  +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool}) ->
  St.HiDisj(8n, a, c):
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +h1: {U32.is_eq(St.Hi(a1), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(U32, St.Hi(a1), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, False{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h2: {U32.is_eq(St.Hi(a2), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), St.add.nat.eq(2n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(2n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, False{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h3: {U32.is_eq(St.Hi(a3), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), St.add.nat.eq(3n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(3n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, False{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h4: {U32.is_eq(St.Hi(a4), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), St.add.nat.eq(4n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(4n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, False{}, True{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h5: {U32.is_eq(St.Hi(a5), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), St.add.nat.eq(5n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(5n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, True{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h6: {U32.is_eq(St.Hi(a6), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), St.add.nat.eq(6n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(6n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, True{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  +h7: {U32.is_eq(St.Hi(a7), St.Hi(c)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), St.add.nat.eq(7n, a)) : {U32.is_eq(St.Hi(_), St.Hi(c)) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(7n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, True{})) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)
  (hne, (h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))))

def bytes.get.store64.hi_ne.go(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(a), +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool},
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  et: {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}) ->
  {XM.Bytes.get(St.Bytes.store64(m, a, w), c) == XM.Bytes.get(m, c) : Word(8n)}:
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : {XM.Bytes.get(XM.Bytes.write_list(_, m, a), c) == XM.Bytes.get(m, c) : Word(8n)}
  St.write_list.hi_ne(bs, m, a, c, hi_disj8.aligned(a, c, ha, hne))

def bytes.get.store64.hi_ne.u(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(a), +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  {XM.Bytes.get(St.Bytes.store64(m, a, w), c) == XM.Bytes.get(m, c) : Word(8n)}:
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  bytes.get.store64.hi_ne.go(m, a, c, w, ha, hne, b0, b1, b2, b3, b4, b5, b6, b7, et)

def bytes.get.store64.hi_ne(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(a), +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool}) ->
  {XM.Bytes.get(St.Bytes.store64(m, a, w), c) == XM.Bytes.get(m, c) : Word(8n)}:
  bytes.get.store64.hi_ne.u(m, a, c, w, ha, hne, St.w64.bytes8(w))

# Pure bit-vector carry monotonicity for j <= 7
def out.ones.id(n: Nat, w: Word(n), c: Bool, hfull: {N.full(n, w) == True{} : Bool}) ->
  {W.out(n, w, Word.zero(n), False{}, c) == c : Bool}:
  match n w c:
    case 0n WNil{} False{}: {==}
    case 0n WNil{} True{}: {==}
    case 1n++p WCon{False{}, +t} +c0: K.ff({W.out(1n+p, WCon{False{}, t}, Word.zero(1n+p), False{}, c0) == c0 : Bool}, hfull)
    case 1n++p WCon{True{}, +t} False{}: out.zero.f(p, t)
    case 1n++p WCon{True{}, +t} True{}: out.ones.id(p, t, True{}, hfull)

def out3.zero_of_7(lo3: Word(3n), j3: Word(3n), h: {W.out(3n, lo3, W.ones(3n), False{}, False{}) == False{} : Bool}) ->
  {W.out(3n, lo3, j3, False{}, False{}) == False{} : Bool}:
  match lo3:
    case WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}:
      match j3:
        case WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}: {==}
        case WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}: {==}
        case WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}: {==}
        case WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}: {==}
        case WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}: {==}
        case WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}: {==}
        case WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}: {==}
        case WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}: K.ft({W.out(3n, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}: K.ft({W.out(3n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}: K.ft({W.out(3n, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}: K.ft({W.out(3n, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}: K.ft({W.out(3n, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}: K.ft({W.out(3n, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)
    case WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}: K.ft({W.out(3n, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}, j3, False{}, False{}) == False{} : Bool}, h)

def carry.mono.hi(+w: Word(32n), +jw: Word(32n), full: Bool,
  +ef: {N.full(29n, Sd.Word.high(3n, 29n, w)) == full : Bool},
  h7: {W.out(32n, w, H.bits(7), False{}, False{}) == False{} : Bool},
  hj: {Cmp.is_le(Word.cmp(32n, jw, H.bits(7))) == True{} : Bool}) ->
  {W.out(32n, w, jw, False{}, False{}) == False{} : Bool}:
  match full:
    case False{}:
      +hzj: {Sd.Word.high(3n, 29n, jw) == Word.zero(29n) : Word(29n)} = XMm.le_pad_zero(3n, 29n, jw, W.ones(3n), hj)
      %W.cat.eta(3n, 29n, w) : {W.out(32n, _, jw, False{}, False{}) == False{} : Bool}
      %W.cat.eta(3n, 29n, jw) : {W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), _, False{}, False{}) == False{} : Bool}
      %Equal.sym(Word(29n), Sd.Word.high(3n, 29n, jw), Word.zero(29n), hzj) :
        {W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, jw), _), False{}, False{}) == False{} : Bool}
      Equal.trans(Bool,
        W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, jw), Word.zero(29n)), False{}, False{}),
        W.out(29n, Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}, W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{})),
        False{},
        XMm.out.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}),
        out.zero_not_full(29n, Sd.Word.high(3n, 29n, w), W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{}), ef))
    case True{}:
      +hzj: {Sd.Word.high(3n, 29n, jw) == Word.zero(29n) : Word(29n)} = XMm.le_pad_zero(3n, 29n, jw, W.ones(3n), hj)
      +h7c: {W.out(29n, Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}, W.out(3n, Sd.Word.low(3n, 29n, w), W.ones(3n), False{}, False{})) == False{} : Bool} =
        (%XMm.out.cat(3n, 29n, Sd.Word.low(3n, 29n, w), W.ones(3n), Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}) : {_ == False{} : Bool};
         %Equal.sym(Word(32n), Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), w, W.cat.eta(3n, 29n, w)) :
           {W.out(32n, _, H.bits(7), False{}, False{}) == False{} : Bool}; h7)
      +h3f: {W.out(3n, Sd.Word.low(3n, 29n, w), W.ones(3n), False{}, False{}) == False{} : Bool} =
        (%out.ones.id(29n, Sd.Word.high(3n, 29n, w), W.out(3n, Sd.Word.low(3n, 29n, w), W.ones(3n), False{}, False{}), ef) : {_ == False{} : Bool}; h7c)
      +hj3: {W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{}) == False{} : Bool} =
        out3.zero_of_7(Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), h3f)
      %W.cat.eta(3n, 29n, w) : {W.out(32n, _, jw, False{}, False{}) == False{} : Bool}
      %W.cat.eta(3n, 29n, jw) : {W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), _, False{}, False{}) == False{} : Bool}
      %Equal.sym(Word(29n), Sd.Word.high(3n, 29n, jw), Word.zero(29n), hzj) :
        {W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, jw), _), False{}, False{}) == False{} : Bool}
      Equal.trans(Bool,
        W.out(32n, Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.high(3n, 29n, w)), Sd.Word.cat(3n, 29n, Sd.Word.low(3n, 29n, jw), Word.zero(29n)), False{}, False{}),
        W.out(29n, Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}, W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{})),
        False{},
        XMm.out.cat(3n, 29n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}),
        Equal.trans(Bool,
          W.out(29n, Sd.Word.high(3n, 29n, w), Word.zero(29n), False{}, W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{})),
          W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{}),
          False{},
          out.ones.id(29n, Sd.Word.high(3n, 29n, w), W.out(3n, Sd.Word.low(3n, 29n, w), Sd.Word.low(3n, 29n, jw), False{}, False{}), ef),
          hj3))

def carry.mono(lo: U32, j: U32, h7: {H.carry(lo, 7) == False{} : Bool}, hj: {U32.is_le(j, 7) == True{} : Bool}) ->
  {H.carry(lo, j) == False{} : Bool}:
  match lo j:
    case U32{+w} U32{+jw}:
      carry.mono.hi(w, jw, N.full(29n, Sd.Word.high(3n, 29n, w)), {==}, h7, hj)

# General 64-bit load preservation from byte-level preservation
def load64.eq_of_bytes(+m1: XM.Bytes, +m2: XM.Bytes, +c: Word(64n),
  g0: {XM.Bytes.get(m1, c) == XM.Bytes.get(m2, c) : Word(8n)},
  g1: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.one())) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())) : Word(8n)},
  g2: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(2n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))) : Word(8n)},
  g3: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(3n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))) : Word(8n)},
  g4: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))) : Word(8n)},
  g5: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))) : Word(8n)},
  g6: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))) : Word(8n)},
  g7: {XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n))) == XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n))) : Word(8n)}) ->
  {St.Bytes.load64(m1, c) == St.Bytes.load64(m2, c) : Word(64n)}:
  %Equal.sym(Word(8n), XM.Bytes.get(m1, c), XM.Bytes.get(m2, c), g0) :
    {XW.U64.of_bytes8(_, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), g1) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), g2) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), g3) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), g4) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), g5) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), g6) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), _, XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n)))) == St.Bytes.load64(m2, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m1, Word.add(64n, c, XW.U64.from_nat(7n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n))), g7) :
    {XW.U64.of_bytes8(XM.Bytes.get(m2, c), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), _) == St.Bytes.load64(m2, c) : Word(64n)}
  {==}

def load64.store64.hi_ne(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(a), +hc: St.Aligned8(c), +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool}) ->
  {St.Bytes.load64(St.Bytes.store64(m, a, w), c) == St.Bytes.load64(m, c) : Word(64n)}:
  load64.eq_of_bytes(St.Bytes.store64(m, a, w), m, c,
    bytes.get.store64.hi_ne(m, a, c, w, ha, hne),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.one()), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.one())), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, False{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(2n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(2n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, True{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(3n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(3n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, True{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(4n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(4n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, False{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(5n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(5n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, False{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(6n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(6n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, True{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    bytes.get.store64.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(7n)), w, ha,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(7n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, True{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)))

def HiNeBase(n: Nat, +a: Word(64n), +hb: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+p: K.P2({U32.is_eq(St.Hi(a), hb) == False{} : Bool}, HiNeBase(p, Word.add(64n, a, XW.U64.one()), hb))

def hi_ne_base8.aligned(+a: Word(64n), +hb: U32, +ha: St.Aligned8(a),
  +hne: {U32.is_eq(St.Hi(a), hb) == False{} : Bool}) ->
  HiNeBase(8n, a, hb):
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +h1: {U32.is_eq(St.Hi(a1), hb) == False{} : Bool} =
    (%Equal.sym(U32, St.Hi(a1), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, False{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h2: {U32.is_eq(St.Hi(a2), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), St.add.nat.eq(2n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(2n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, False{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h3: {U32.is_eq(St.Hi(a3), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), St.add.nat.eq(3n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(3n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, False{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h4: {U32.is_eq(St.Hi(a4), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), St.add.nat.eq(4n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(4n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, False{}, True{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h5: {U32.is_eq(St.Hi(a5), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), St.add.nat.eq(5n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(5n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, True{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h6: {U32.is_eq(St.Hi(a6), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), St.add.nat.eq(6n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(6n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, True{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  +h7: {U32.is_eq(St.Hi(a7), hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), St.add.nat.eq(7n, a)) : {U32.is_eq(St.Hi(_), hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(7n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, True{})) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
  (hne, (h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))))

def mem_bytes.write_list_other(bs: Bs(), +xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +a: Word(64n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), hn: HiNeBase(List.length(&2, Word(8n), bs), a, hi_base)) ->
  St.MemBytes(XM.Bytes.write_list(bs, xbytes, a), hi_base, wbytes):
  match bs:
    case Nil{}: mb
    case Con{+b, +rest}:
      (h0, hr) = hn
      mem_bytes.write_list_other(rest, XM.Bytes.set(xbytes, a, b), hi_base, wbytes, Word.add(64n, a, XW.U64.one()),
        St.mem_bytes.set_other(xbytes, hi_base, wbytes, a, b, mb, h0), hr)

def mem_bytes.store64.aligned_other.u(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +a: Word(64n), +w: Word(64n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), +ha: St.Aligned8(a), hne: {U32.is_eq(St.Hi(a), hi_base) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  St.MemBytes(St.Bytes.store64(xbytes, a, w), hi_base, wbytes):
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : St.MemBytes(XM.Bytes.write_list(_, xbytes, a), hi_base, wbytes)
  mem_bytes.write_list_other(bs, xbytes, hi_base, wbytes, a, mb, hi_ne_base8.aligned(a, hi_base, ha, hne))

def mem_bytes.store64.aligned_other(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +a: Word(64n), +w: Word(64n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), +ha: St.Aligned8(a), hne: {U32.is_eq(St.Hi(a), hi_base) == False{} : Bool}) ->
  St.MemBytes(St.Bytes.store64(xbytes, a, w), hi_base, wbytes):
  mem_bytes.store64.aligned_other.u(xbytes, hi_base, wbytes, a, w, mb, ha, hne, St.w64.bytes8(w))

def ge256_8.aligned(+a: Word(64n), +ha: St.Aligned8(a), +hge: {U32.is_le(256, St.Hi(a)) == True{} : Bool}) ->
  St.Ge256(8n, a):
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +h1: {U32.is_le(256, St.Hi(a1)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(a1), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, False{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h2: {U32.is_le(256, St.Hi(a2)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), St.add.nat.eq(2n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(2n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, False{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h3: {U32.is_le(256, St.Hi(a3)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), St.add.nat.eq(3n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(3n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, False{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h4: {U32.is_le(256, St.Hi(a4)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), St.add.nat.eq(4n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(4n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, False{}, True{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h5: {U32.is_le(256, St.Hi(a5)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), St.add.nat.eq(5n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(5n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, False{}, True{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h6: {U32.is_le(256, St.Hi(a6)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), St.add.nat.eq(6n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(6n))), St.Hi(a), aligned8.add_k.hi(a, ha, False{}, True{}, True{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h7: {U32.is_le(256, St.Hi(a7)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), St.add.nat.eq(7n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(Word.add(64n, a, XW.U64.from_nat(7n))), St.Hi(a), aligned8.add_k.hi(a, ha, True{}, True{}, True{})) : {U32.is_le(256, _) == True{} : Bool}; hge)
  (hge, (h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))))

def code_same.write_list(bs: Bs(), +m: XM.Bytes, +m0: XM.Bytes, +a: Word(64n),
  cs: St.CodeSame(m, m0), hg: St.Ge256(List.length(&2, Word(8n), bs), a)) ->
  St.CodeSame(XM.Bytes.write_list(bs, m, a), m0):
  match bs:
    case Nil{}: cs
    case Con{+b, +rest}:
      (h0, hr) = hg
      code_same.write_list(rest, XM.Bytes.set(m, a, b), m0, Word.add(64n, a, XW.U64.one()),
        St.code_same.set(m, m0, a, b, cs, h0), hr)

def code_same.store64.aligned.u(+m: XM.Bytes, +m0: XM.Bytes, +a: Word(64n), +w: Word(64n),
  cs: St.CodeSame(m, m0), +ha: St.Aligned8(a), hge: {U32.is_le(256, St.Hi(a)) == True{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  St.CodeSame(St.Bytes.store64(m, a, w), m0):
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : St.CodeSame(XM.Bytes.write_list(_, m, a), m0)
  code_same.write_list(bs, m, m0, a, cs, ge256_8.aligned(a, ha, hge))

def code_same.store64.aligned(+m: XM.Bytes, +m0: XM.Bytes, +a: Word(64n), +w: Word(64n),
  cs: St.CodeSame(m, m0), +ha: St.Aligned8(a), hge: {U32.is_le(256, St.Hi(a)) == True{} : Bool}) ->
  St.CodeSame(St.Bytes.store64(m, a, w), m0):
  code_same.store64.aligned.u(m, m0, a, w, cs, ha, hge, St.w64.bytes8(w))

# 3. Aligned8 preservation under +/- 8 and +/- (slot * 8)
# --------------------------------------------------------

def aligned8.of_shl3(+hi: U32, +s: U32) -> St.Aligned8(H.W64(hi, U32.shln(s, 3n))):
  match s:
    case U32{WCon{_, WCon{_, WCon{_, _}}}}:
      ({==}, ({==}, {==}))

def aligned8.add(a: Word(64n), b: Word(64n), ha: St.Aligned8(a), hb: St.Aligned8(b)) -> St.Aligned8(Word.add(64n, a, b)):
  match a b:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+b0, WCon{+b1, WCon{+b2, +bt}}}:
      (ea0, (ea1, ea2)) = ha
      (eb0, (eb1, eb2)) = hb
      %Equal.sym(Bool, a0, False{}, ea0) : St.Aligned8(Word.add(64n, WCon{_, WCon{a1, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a1, False{}, ea1) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{_, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a2, False{}, ea2) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{_, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b0, False{}, eb0) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{_, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b1, False{}, eb1) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{_, WCon{b2, bt}}}))
      %Equal.sym(Bool, b2, False{}, eb2) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{False{}, WCon{_, bt}}}))
      ({==}, ({==}, {==}))

def aligned8.sub(a: Word(64n), b: Word(64n), ha: St.Aligned8(a), hb: St.Aligned8(b)) -> St.Aligned8(Word.sub(64n, a, b)):
  match a b:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+b0, WCon{+b1, WCon{+b2, +bt}}}:
      (ea0, (ea1, ea2)) = ha
      (eb0, (eb1, eb2)) = hb
      %Equal.sym(Bool, a0, False{}, ea0) : St.Aligned8(Word.sub(64n, WCon{_, WCon{a1, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a1, False{}, ea1) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{_, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a2, False{}, ea2) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{_, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b0, False{}, eb0) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{_, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b1, False{}, eb1) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{_, WCon{b2, bt}}}))
      %Equal.sym(Bool, b2, False{}, eb2) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{False{}, WCon{_, bt}}}))
      ({==}, ({==}, {==}))

def aligned8.stack_rsp() -> St.Aligned8(XEl.Stack.rsp()):
  ({==}, ({==}, {==}))

# 4. Code region preservation (Hi == 0 bytes untouched by writes with Hi != 0)
# ----------------------------------------------------------------------------

def CodeAt(bs: Bs(), +m: XM.Bytes, +va: Word(64n)) -> Type:
  Dc.BytesAt(bs, m, va) &
    K.P2({St.Hi(va) == 0 : U32}, {H.carry(St.Lo(va), U32.from_nat(List.length(&2, Word(8n), bs))) == False{} : Bool})

def HiZero(n: Nat, +va: Word(64n)) -> Data:
  match n:
    case 0n: Unit
    case 1n+p: K.P2({U32.is_lt(St.Hi(va), 256) == True{} : Bool}, HiZero(p, Word.add(64n, va, XW.U64.one())))

def code_same.bytes_at(bs: Bs(), +m: XM.Bytes, +m0: XM.Bytes, +va: Word(64n),
  +cs: St.CodeSame(m, m0), h0: Dc.BytesAt(bs, m0, va),
  hz: HiZero(List.length(&2, Word(8n), bs), va)) ->
  Dc.BytesAt(bs, m, va):
  match bs:
    case Nil{}: Unit{}
    case Con{+b, +rest}:
      (hb, hr) = h0
      (hc0, hcr) = hz
      (Equal.trans(Word(8n), XM.Bytes.get(m, va), XM.Bytes.get(m0, va), b,
         St.code_same.get(m, m0, va, cs, hc0), hb),
       code_same.bytes_at(rest, m, m0, Word.add(64n, va, XW.U64.one()), cs, hr, hcr))

# 5. MemBytes 64-bit & 8-bit load/store correspondence with Wasm.Mem
# ------------------------------------------------------------------

def w64.add_k.no_carry(+hb: U32, +lo: U32, +k: U32, hnc: {H.carry(lo, k) == False{} : Bool}) ->
  {Word.add(64n, H.W64(hb, lo), H.W64(0, k)) == H.W64(hb, U32.add(lo, k)) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(hb, lo), H.W64(0, k)),
    H.W64(H.plus(hb, 0, H.carry(lo, k)), U32.add(lo, k)),
    H.W64(hb, U32.add(lo, k)),
    H.add(hb, lo, 0, k),
    (%Equal.sym(Bool, H.carry(lo, k), False{}, hnc) : {H.W64(H.plus(hb, 0, _), U32.add(lo, k)) == H.W64(hb, U32.add(lo, k)) : Word(64n)};
     %Equal.sym(U32, H.plus(hb, 0, False{}), U32.add(hb, 0), H.plus.f(hb, 0)) : {H.W64(_, U32.add(lo, k)) == H.W64(hb, U32.add(lo, k)) : Word(64n)};
     Equal.cong(U32, Word(64n), z => H.W64(z, U32.add(lo, k)), U32.add(hb, 0), hb, H.u32.add.zero(hb))))

def word_inc_k.eq(+lo: U32, hnc: {H.carry(lo, 1) == False{} : Bool}) ->
  {Word.inc(64n, H.W64(0, lo)) == H.W64(0, U32.add(lo, 1)) : Word(64n)}:
  Equal.trans(Word(64n), Word.inc(64n, H.W64(0, lo)), Word.add(64n, H.W64(0, lo), H.W64(0, 1)), H.W64(0, U32.add(lo, 1)),
    Equal.sym(Word(64n), Word.add(64n, H.W64(0, lo), XW.U64.one()), Word.inc(64n, H.W64(0, lo)), St.add.one.is_inc(H.W64(0, lo))),
    w64.add_k.no_carry(0, lo, 1, hnc))

# Helper: cat(8, 0, b, WNil) == b
def cat8.nil(b: Word(8n)) -> {Sd.Word.cat(8n, 0n, b, WNil{}) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def mem_bytes.load8(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, lo: U32,
  mb: St.MemBytes(xbytes, hi_base, wbytes)) ->
  {XM.Bytes.get(xbytes, H.W64(hi_base, lo)) == WmM.Wasm.Bytes.read(1n, False{}, wbytes, H.W64(0, lo)) : Word(8n)}:
  match lo:
    case U32{+w}:
      Equal.trans(Word(8n), XM.Bytes.get(xbytes, H.W64(hi_base, U32{w})),
        WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wbytes),
        Sd.Word.cat(8n, 0n, WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wbytes), WNil{}),
        St.mem_bytes.get(xbytes, hi_base, wbytes, w, mb),
        Equal.sym(Word(8n), Sd.Word.cat(8n, 0n, WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wbytes), WNil{}),
          WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wbytes),
          cat8.nil(WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wbytes))))

def mem_bytes.store8(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, lo: U32, b: Word(8n),
  mb: St.MemBytes(xbytes, hi_base, wbytes)) ->
  St.MemBytes(XM.Bytes.set(xbytes, H.W64(hi_base, lo), b), hi_base, WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wbytes, b)):
  match lo b:
    case U32{+w} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      St.mem_bytes.set_same(xbytes, hi_base, wbytes, w, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, mb)

def mem_bytes.get_u32(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, u: U32,
  mb: St.MemBytes(xbytes, hi_base, wbytes)) ->
  {XM.Bytes.get(xbytes, H.W64(hi_base, u)) == WmM.Wasm.Bytes.get(False{}, H.W64(0, u), wbytes) : Word(8n)}:
  match u:
    case U32{+w}: St.mem_bytes.get(xbytes, hi_base, wbytes, w, mb)

def mem_bytes.byte_k(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32, +k: U32,
  mb: St.MemBytes(xbytes, hi_base, wbytes), hnc: {H.carry(lo, k) == False{} : Bool}) ->
  {XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), H.W64(0, k))) ==
   WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, k)), wbytes) : Word(8n)}:
  %Equal.sym(Word(64n), Word.add(64n, H.W64(hi_base, lo), H.W64(0, k)), H.W64(hi_base, U32.add(lo, k)), w64.add_k.no_carry(hi_base, lo, k, hnc)) :
    {XM.Bytes.get(xbytes, _) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, k)), wbytes) : Word(8n)}
  mem_bytes.get_u32(xbytes, hi_base, wbytes, U32.add(lo, k), mb)

def wasm_inc_step(+lo: U32, +k: U32, +hnc: {H.carry(lo, k) == False{} : Bool}, h1: {H.carry(lo, U32.add(k, 1)) == False{} : Bool},
  hk1: {H.carry(k, 1) == False{} : Bool}) ->
  {Word.inc(64n, H.W64(0, U32.add(lo, k))) == H.W64(0, U32.add(lo, U32.add(k, 1))) : Word(64n)}:
  +e0: {Word.inc(64n, H.W64(0, U32.add(lo, k))) == Word.add(64n, Word.add(64n, H.W64(0, lo), H.W64(0, k)), H.W64(0, 1)) : Word(64n)} =
    Equal.trans(Word(64n), Word.inc(64n, H.W64(0, U32.add(lo, k))), Word.add(64n, H.W64(0, U32.add(lo, k)), H.W64(0, 1)),
      Word.add(64n, Word.add(64n, H.W64(0, lo), H.W64(0, k)), H.W64(0, 1)),
      Equal.sym(Word(64n), Word.add(64n, H.W64(0, U32.add(lo, k)), XW.U64.one()), Word.inc(64n, H.W64(0, U32.add(lo, k))), St.add.one.is_inc(H.W64(0, U32.add(lo, k)))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 1)), H.W64(0, U32.add(lo, k)), Word.add(64n, H.W64(0, lo), H.W64(0, k)),
        Equal.sym(Word(64n), Word.add(64n, H.W64(0, lo), H.W64(0, k)), H.W64(0, U32.add(lo, k)), w64.add_k.no_carry(0, lo, k, hnc))))
  Equal.trans(Word(64n), Word.inc(64n, H.W64(0, U32.add(lo, k))),
    Word.add(64n, H.W64(0, lo), H.W64(0, U32.add(k, 1))),
    H.W64(0, U32.add(lo, U32.add(k, 1))),
    Equal.trans(Word(64n), Word.inc(64n, H.W64(0, U32.add(lo, k))),
      Word.add(64n, Word.add(64n, H.W64(0, lo), H.W64(0, k)), H.W64(0, 1)),
      Word.add(64n, H.W64(0, lo), H.W64(0, U32.add(k, 1))),
      e0, XMm.sum3.eq(lo, k, 1, hk1)),
    w64.add_k.no_carry(0, lo, U32.add(k, 1), h1))

def of_bytes8.cat(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n), b4: Word(8n), b5: Word(8n), b6: Word(8n), b7: Word(8n)) ->
  {XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) ==
   Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3,
     Sd.Word.cat(8n, 24n, b4, Sd.Word.cat(8n, 16n, b5, Sd.Word.cat(8n, 8n, b6, Sd.Word.cat(8n, 0n, b7, WNil{})))))))) : Word(64n)}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def mem_bytes.load64(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32,
  +mb: St.MemBytes(xbytes, hi_base, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  {St.Bytes.load64(xbytes, H.W64(hi_base, lo)) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, H.W64(0, lo)) : Word(64n)}:
  +c0 = carry.mono(lo, 0, hnc7, {==})
  +c1 = carry.mono(lo, 1, hnc7, {==})
  +c2 = carry.mono(lo, 2, hnc7, {==})
  +c3 = carry.mono(lo, 3, hnc7, {==})
  +c4 = carry.mono(lo, 4, hnc7, {==})
  +c5 = carry.mono(lo, 5, hnc7, {==})
  +c6 = carry.mono(lo, 6, hnc7, {==})
  +a0 = H.W64(0, lo)
  +a1 = Word.inc(64n, a0)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +a4 = Word.inc(64n, a3)
  +a5 = Word.inc(64n, a4)
  +a6 = Word.inc(64n, a5)
  +a7 = Word.inc(64n, a6)
  +ea1: {a1 == H.W64(0, U32.add(lo, 1)) : Word(64n)} = word_inc_k.eq(lo, c1)
  +ea2: {a2 == H.W64(0, U32.add(lo, 2)) : Word(64n)} =
    Equal.trans(Word(64n), a2, Word.inc(64n, H.W64(0, U32.add(lo, 1))), H.W64(0, U32.add(lo, 2)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a1, H.W64(0, U32.add(lo, 1)), ea1), wasm_inc_step(lo, 1, c1, c2, {==}))
  +ea3: {a3 == H.W64(0, U32.add(lo, 3)) : Word(64n)} =
    Equal.trans(Word(64n), a3, Word.inc(64n, H.W64(0, U32.add(lo, 2))), H.W64(0, U32.add(lo, 3)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a2, H.W64(0, U32.add(lo, 2)), ea2), wasm_inc_step(lo, 2, c2, c3, {==}))
  +ea4: {a4 == H.W64(0, U32.add(lo, 4)) : Word(64n)} =
    Equal.trans(Word(64n), a4, Word.inc(64n, H.W64(0, U32.add(lo, 3))), H.W64(0, U32.add(lo, 4)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a3, H.W64(0, U32.add(lo, 3)), ea3), wasm_inc_step(lo, 3, c3, c4, {==}))
  +ea5: {a5 == H.W64(0, U32.add(lo, 5)) : Word(64n)} =
    Equal.trans(Word(64n), a5, Word.inc(64n, H.W64(0, U32.add(lo, 4))), H.W64(0, U32.add(lo, 5)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a4, H.W64(0, U32.add(lo, 4)), ea4), wasm_inc_step(lo, 4, c4, c5, {==}))
  +ea6: {a6 == H.W64(0, U32.add(lo, 6)) : Word(64n)} =
    Equal.trans(Word(64n), a6, Word.inc(64n, H.W64(0, U32.add(lo, 5))), H.W64(0, U32.add(lo, 6)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a5, H.W64(0, U32.add(lo, 5)), ea5), wasm_inc_step(lo, 5, c5, c6, {==}))
  +ea7: {a7 == H.W64(0, U32.add(lo, 7)) : Word(64n)} =
    Equal.trans(Word(64n), a7, Word.inc(64n, H.W64(0, U32.add(lo, 6))), H.W64(0, U32.add(lo, 7)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a6, H.W64(0, U32.add(lo, 6)), ea6), wasm_inc_step(lo, 6, c6, hnc7, {==}))
  +g0: {XM.Bytes.get(xbytes, H.W64(hi_base, lo)) == WmM.Wasm.Bytes.get(False{}, a0, wbytes) : Word(8n)} =
    (%H.u32.add.zero(lo) : {XM.Bytes.get(xbytes, H.W64(hi_base, lo)) == WmM.Wasm.Bytes.get(False{}, H.W64(0, _), wbytes) : Word(8n)};
     %X.adc.zero(64n, H.W64(hi_base, lo)) : {XM.Bytes.get(xbytes, _) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 0)), wbytes) : Word(8n)};
     mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 0, mb, c0))
  +g1 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.one())), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 1)), wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 1, mb, c1), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 1)), a1, Equal.sym(Word(64n), a1, H.W64(0, U32.add(lo, 1)), ea1)))
  +g2 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(2n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 2)), wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 2, mb, c2), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 2)), a2, Equal.sym(Word(64n), a2, H.W64(0, U32.add(lo, 2)), ea2)))
  +g3 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(3n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 3)), wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 3, mb, c3), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 3)), a3, Equal.sym(Word(64n), a3, H.W64(0, U32.add(lo, 3)), ea3)))
  +g4 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(4n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 4)), wbytes), WmM.Wasm.Bytes.get(False{}, a4, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 4, mb, c4), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 4)), a4, Equal.sym(Word(64n), a4, H.W64(0, U32.add(lo, 4)), ea4)))
  +g5 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(5n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 5)), wbytes), WmM.Wasm.Bytes.get(False{}, a5, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 5, mb, c5), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 5)), a5, Equal.sym(Word(64n), a5, H.W64(0, U32.add(lo, 5)), ea5)))
  +g6 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(6n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 6)), wbytes), WmM.Wasm.Bytes.get(False{}, a6, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 6, mb, c6), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 6)), a6, Equal.sym(Word(64n), a6, H.W64(0, U32.add(lo, 6)), ea6)))
  +g7 = Equal.trans(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, H.W64(hi_base, lo), XW.U64.from_nat(7n))), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32.add(lo, 7)), wbytes), WmM.Wasm.Bytes.get(False{}, a7, wbytes),
    mem_bytes.byte_k(xbytes, hi_base, wbytes, lo, 7, mb, hnc7), Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.get(False{}, z, wbytes), H.W64(0, U32.add(lo, 7)), a7, Equal.sym(Word(64n), a7, H.W64(0, U32.add(lo, 7)), ea7)))
  +b = H.W64(hi_base, lo)
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, b), WmM.Wasm.Bytes.get(False{}, a0, wbytes), g0) :
    {XW.U64.of_bytes8(_, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.one())), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(2n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(3n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(4n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.one())), WmM.Wasm.Bytes.get(False{}, a1, wbytes), g1) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(2n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(3n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(4n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(2n))), WmM.Wasm.Bytes.get(False{}, a2, wbytes), g2) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(3n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(4n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(3n))), WmM.Wasm.Bytes.get(False{}, a3, wbytes), g3) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(4n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(4n))), WmM.Wasm.Bytes.get(False{}, a4, wbytes), g4) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(5n))), WmM.Wasm.Bytes.get(False{}, a5, wbytes), g5) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes), WmM.Wasm.Bytes.get(False{}, a4, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(6n))), WmM.Wasm.Bytes.get(False{}, a6, wbytes), g6) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes), WmM.Wasm.Bytes.get(False{}, a4, wbytes), WmM.Wasm.Bytes.get(False{}, a5, wbytes), _, XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n)))) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xbytes, Word.add(64n, b, XW.U64.from_nat(7n))), WmM.Wasm.Bytes.get(False{}, a7, wbytes), g7) :
    {XW.U64.of_bytes8(WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes), WmM.Wasm.Bytes.get(False{}, a2, wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes), WmM.Wasm.Bytes.get(False{}, a4, wbytes), WmM.Wasm.Bytes.get(False{}, a5, wbytes), WmM.Wasm.Bytes.get(False{}, a6, wbytes), _) == WmM.Wasm.Bytes.read(8n, False{}, wbytes, a0) : Word(64n)}
  of_bytes8.cat(
    WmM.Wasm.Bytes.get(False{}, a0, wbytes), WmM.Wasm.Bytes.get(False{}, a1, wbytes),
    WmM.Wasm.Bytes.get(False{}, a2, wbytes), WmM.Wasm.Bytes.get(False{}, a3, wbytes),
    WmM.Wasm.Bytes.get(False{}, a4, wbytes), WmM.Wasm.Bytes.get(False{}, a5, wbytes),
    WmM.Wasm.Bytes.get(False{}, a6, wbytes), WmM.Wasm.Bytes.get(False{}, a7, wbytes))

# 64-bit MemBytes store correspondence (exact match with Wasm.Bytes.write 8n)
def mem_bytes.set_same_u32(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, lo: U32, +b: Word(8n),
  mb: St.MemBytes(xbytes, hi_base, wbytes)) ->
  St.MemBytes(XM.Bytes.set(xbytes, H.W64(hi_base, lo), b), hi_base, WmM.Wasm.Bytes.set(False{}, H.W64(0, lo), wbytes, b)):
  match lo:
    case U32{+w}: St.mem_bytes.set_same(xbytes, hi_base, wbytes, w, b, mb)

def mem_bytes.store64.step(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32,
  b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n), b4: Word(8n), b5: Word(8n), b6: Word(8n), b7: Word(8n),
  mb: St.MemBytes(xbytes, hi_base, wbytes),
  ex1: {Word.add(64n, H.W64(hi_base, lo), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 1)) : Word(64n)},
  ex2: {Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 2)) : Word(64n)},
  ex3: {Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 3)) : Word(64n)},
  ex4: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 4)) : Word(64n)},
  ex5: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 5)) : Word(64n)},
  ex6: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 6)) : Word(64n)},
  ex7: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == H.W64(hi_base, U32.add(lo, 7)) : Word(64n)},
  ea1: {Word.inc(64n, H.W64(0, lo)) == H.W64(0, U32.add(lo, 1)) : Word(64n)},
  ea2: {Word.inc(64n, Word.inc(64n, H.W64(0, lo))) == H.W64(0, U32.add(lo, 2)) : Word(64n)},
  ea3: {Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))) == H.W64(0, U32.add(lo, 3)) : Word(64n)},
  ea4: {Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))) == H.W64(0, U32.add(lo, 4)) : Word(64n)},
  ea5: {Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))) == H.W64(0, U32.add(lo, 5)) : Word(64n)},
  ea6: {Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))) == H.W64(0, U32.add(lo, 6)) : Word(64n)},
  ea7: {Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))) == H.W64(0, U32.add(lo, 7)) : Word(64n)}) ->
  St.MemBytes(
    XM.Bytes.write_list([b0, b1, b2, b3, b4, b5, b6, b7], xbytes, H.W64(hi_base, lo)), hi_base,
    WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes,
      Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3,
        Sd.Word.cat(8n, 24n, b4, Sd.Word.cat(8n, 16n, b5, Sd.Word.cat(8n, 8n, b6, Sd.Word.cat(8n, 0n, b7, WNil{})))))))))):
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WNil{}}}}}}}}}
         WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WNil{}}}}}}}}}
         WCon{+d0, WCon{+d1, WCon{+d2, WCon{+d3, WCon{+d4, WCon{+d5, WCon{+d6, WCon{+d7, WNil{}}}}}}}}}
         WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, WCon{+e5, WCon{+e6, WCon{+e7, WNil{}}}}}}}}}
         WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WCon{+f7, WNil{}}}}}}}}}
         WCon{+g0, WCon{+g1, WCon{+g2, WCon{+g3, WCon{+g4, WCon{+g5, WCon{+g6, WCon{+g7, WNil{}}}}}}}}}
         WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WNil{}}}}}}}}}
         WCon{+i0, WCon{+i1, WCon{+i2, WCon{+i3, WCon{+i4, WCon{+i5, WCon{+i6, WCon{+i7, WNil{}}}}}}}}}:
      +v0: Word(8n) = WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}
      +v1: Word(8n) = WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}}
      +v2: Word(8n) = WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}}
      +v3: Word(8n) = WCon{e0, WCon{e1, WCon{e2, WCon{e3, WCon{e4, WCon{e5, WCon{e6, WCon{e7, WNil{}}}}}}}}}
      +v4: Word(8n) = WCon{f0, WCon{f1, WCon{f2, WCon{f3, WCon{f4, WCon{f5, WCon{f6, WCon{f7, WNil{}}}}}}}}}
      +v5: Word(8n) = WCon{g0, WCon{g1, WCon{g2, WCon{g3, WCon{g4, WCon{g5, WCon{g6, WCon{g7, WNil{}}}}}}}}}
      +v6: Word(8n) = WCon{h0, WCon{h1, WCon{h2, WCon{h3, WCon{h4, WCon{h5, WCon{h6, WCon{h7, WNil{}}}}}}}}}
      +v7: Word(8n) = WCon{i0, WCon{i1, WCon{i2, WCon{i3, WCon{i4, WCon{i5, WCon{i6, WCon{i7, WNil{}}}}}}}}}
      +xm0 = XM.Bytes.set(xbytes, H.W64(hi_base, lo), v0)
      +wm0 = WmM.Wasm.Bytes.set(False{}, H.W64(0, lo), wbytes, v0)
      +mb0 = mem_bytes.set_same_u32(xbytes, hi_base, wbytes, lo, v0, mb)
      +mb1 = mem_bytes.set_same_u32(xm0, hi_base, wm0, U32.add(lo, 1), v1, mb0)
      +xm1 = XM.Bytes.set(xm0, H.W64(hi_base, U32.add(lo, 1)), v1)
      +wm1 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 1)), wm0, v1)
      +mb2 = mem_bytes.set_same_u32(xm1, hi_base, wm1, U32.add(lo, 2), v2, mb1)
      +xm2 = XM.Bytes.set(xm1, H.W64(hi_base, U32.add(lo, 2)), v2)
      +wm2 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 2)), wm1, v2)
      +mb3 = mem_bytes.set_same_u32(xm2, hi_base, wm2, U32.add(lo, 3), v3, mb2)
      +xm3 = XM.Bytes.set(xm2, H.W64(hi_base, U32.add(lo, 3)), v3)
      +wm3 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 3)), wm2, v3)
      +mb4 = mem_bytes.set_same_u32(xm3, hi_base, wm3, U32.add(lo, 4), v4, mb3)
      +xm4 = XM.Bytes.set(xm3, H.W64(hi_base, U32.add(lo, 4)), v4)
      +wm4 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 4)), wm3, v4)
      +mb5 = mem_bytes.set_same_u32(xm4, hi_base, wm4, U32.add(lo, 5), v5, mb4)
      +xm5 = XM.Bytes.set(xm4, H.W64(hi_base, U32.add(lo, 5)), v5)
      +wm5 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 5)), wm4, v5)
      +mb6 = mem_bytes.set_same_u32(xm5, hi_base, wm5, U32.add(lo, 6), v6, mb5)
      +xm6 = XM.Bytes.set(xm5, H.W64(hi_base, U32.add(lo, 6)), v6)
      +wm6 = WmM.Wasm.Bytes.set(False{}, H.W64(0, U32.add(lo, 6)), wm5, v6)
      +mb7 = mem_bytes.set_same_u32(xm6, hi_base, wm6, U32.add(lo, 7), v7, mb6)
      %Equal.sym(Word(64n), Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), H.W64(hi_base, U32.add(lo, 1)), ex1) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xm0, _, v1),
          Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), v2),
          Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), v3),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v4),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v5),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 2)), ex2) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xm1, _, v2),
          Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), v3),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v4),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v5),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 3)), ex3) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xm2, _, v3),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v4),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v5),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 4)), ex4) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xm3, _, v4),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v5),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 5)), ex5) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xm4, _, v5),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 6)), ex6) :
        St.MemBytes(XM.Bytes.set(XM.Bytes.set(xm5, _, v6),
          Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), v7),
          hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, H.W64(hi_base, lo), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), H.W64(hi_base, U32.add(lo, 7)), ex7) :
        St.MemBytes(XM.Bytes.set(xm6, _, v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, Word.inc(64n, H.W64(0, lo)), wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, H.W64(0, lo)), H.W64(0, U32.add(lo, 1)), ea1) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, H.W64(0, lo))),
                      WmM.Wasm.Bytes.set(False{}, _, wm0, v1), v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, H.W64(0, lo))), H.W64(0, U32.add(lo, 2)), ea2) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))),
                    WmM.Wasm.Bytes.set(False{}, _, wm1, v2), v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))), H.W64(0, U32.add(lo, 3)), ea3) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))),
                  WmM.Wasm.Bytes.set(False{}, _, wm2, v3), v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))), H.W64(0, U32.add(lo, 4)), ea4) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))),
                WmM.Wasm.Bytes.set(False{}, _, wm3, v4), v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))), H.W64(0, U32.add(lo, 5)), ea5) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))),
              WmM.Wasm.Bytes.set(False{}, _, wm4, v5), v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo))))))), H.W64(0, U32.add(lo, 6)), ea6) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))),
            WmM.Wasm.Bytes.set(False{}, _, wm5, v6), v7))
      %Equal.sym(Word(64n), Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, H.W64(0, lo)))))))), H.W64(0, U32.add(lo, 7)), ea7) :
        St.MemBytes(XM.Bytes.set(xm6, H.W64(hi_base, U32.add(lo, 7)), v7), hi_base,
          WmM.Wasm.Bytes.set(False{}, _, wm6, v7))
      mb7

def mem_bytes.store64.go(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  St.MemBytes(
    XM.Bytes.write_list([b0, b1, b2, b3, b4, b5, b6, b7], xbytes, H.W64(hi_base, lo)), hi_base,
    WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes, XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7))):
  +c1 = carry.mono(lo, 1, hnc7, {==})
  +c2 = carry.mono(lo, 2, hnc7, {==})
  +c3 = carry.mono(lo, 3, hnc7, {==})
  +c4 = carry.mono(lo, 4, hnc7, {==})
  +c5 = carry.mono(lo, 5, hnc7, {==})
  +c6 = carry.mono(lo, 6, hnc7, {==})
  +x0 = H.W64(hi_base, lo)
  +x1 = Word.add(64n, x0, XW.U64.one())
  +x2 = Word.add(64n, x1, XW.U64.one())
  +x3 = Word.add(64n, x2, XW.U64.one())
  +x4 = Word.add(64n, x3, XW.U64.one())
  +x5 = Word.add(64n, x4, XW.U64.one())
  +x6 = Word.add(64n, x5, XW.U64.one())
  +x7 = Word.add(64n, x6, XW.U64.one())
  +ex1: {x1 == H.W64(hi_base, U32.add(lo, 1)) : Word(64n)} = w64.add_k.no_carry(hi_base, lo, 1, c1)
  +ex2: {x2 == H.W64(hi_base, U32.add(lo, 2)) : Word(64n)} =
    Equal.trans(Word(64n), x2, Word.add(64n, x0, XW.U64.from_nat(2n)), H.W64(hi_base, U32.add(lo, 2)),
      St.add.nat.eq(2n, x0), w64.add_k.no_carry(hi_base, lo, 2, c2))
  +ex3: {x3 == H.W64(hi_base, U32.add(lo, 3)) : Word(64n)} =
    Equal.trans(Word(64n), x3, Word.add(64n, x0, XW.U64.from_nat(3n)), H.W64(hi_base, U32.add(lo, 3)),
      St.add.nat.eq(3n, x0), w64.add_k.no_carry(hi_base, lo, 3, c3))
  +ex4: {x4 == H.W64(hi_base, U32.add(lo, 4)) : Word(64n)} =
    Equal.trans(Word(64n), x4, Word.add(64n, x0, XW.U64.from_nat(4n)), H.W64(hi_base, U32.add(lo, 4)),
      St.add.nat.eq(4n, x0), w64.add_k.no_carry(hi_base, lo, 4, c4))
  +ex5: {x5 == H.W64(hi_base, U32.add(lo, 5)) : Word(64n)} =
    Equal.trans(Word(64n), x5, Word.add(64n, x0, XW.U64.from_nat(5n)), H.W64(hi_base, U32.add(lo, 5)),
      St.add.nat.eq(5n, x0), w64.add_k.no_carry(hi_base, lo, 5, c5))
  +ex6: {x6 == H.W64(hi_base, U32.add(lo, 6)) : Word(64n)} =
    Equal.trans(Word(64n), x6, Word.add(64n, x0, XW.U64.from_nat(6n)), H.W64(hi_base, U32.add(lo, 6)),
      St.add.nat.eq(6n, x0), w64.add_k.no_carry(hi_base, lo, 6, c6))
  +ex7: {x7 == H.W64(hi_base, U32.add(lo, 7)) : Word(64n)} =
    Equal.trans(Word(64n), x7, Word.add(64n, x0, XW.U64.from_nat(7n)), H.W64(hi_base, U32.add(lo, 7)),
      St.add.nat.eq(7n, x0), w64.add_k.no_carry(hi_base, lo, 7, hnc7))
  +a0 = H.W64(0, lo)
  +a1 = Word.inc(64n, a0)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +a4 = Word.inc(64n, a3)
  +a5 = Word.inc(64n, a4)
  +a6 = Word.inc(64n, a5)
  +a7 = Word.inc(64n, a6)
  +ea1: {a1 == H.W64(0, U32.add(lo, 1)) : Word(64n)} = word_inc_k.eq(lo, c1)
  +ea2: {a2 == H.W64(0, U32.add(lo, 2)) : Word(64n)} =
    Equal.trans(Word(64n), a2, Word.inc(64n, H.W64(0, U32.add(lo, 1))), H.W64(0, U32.add(lo, 2)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a1, H.W64(0, U32.add(lo, 1)), ea1), wasm_inc_step(lo, 1, c1, c2, {==}))
  +ea3: {a3 == H.W64(0, U32.add(lo, 3)) : Word(64n)} =
    Equal.trans(Word(64n), a3, Word.inc(64n, H.W64(0, U32.add(lo, 2))), H.W64(0, U32.add(lo, 3)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a2, H.W64(0, U32.add(lo, 2)), ea2), wasm_inc_step(lo, 2, c2, c3, {==}))
  +ea4: {a4 == H.W64(0, U32.add(lo, 4)) : Word(64n)} =
    Equal.trans(Word(64n), a4, Word.inc(64n, H.W64(0, U32.add(lo, 3))), H.W64(0, U32.add(lo, 4)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a3, H.W64(0, U32.add(lo, 3)), ea3), wasm_inc_step(lo, 3, c3, c4, {==}))
  +ea5: {a5 == H.W64(0, U32.add(lo, 5)) : Word(64n)} =
    Equal.trans(Word(64n), a5, Word.inc(64n, H.W64(0, U32.add(lo, 4))), H.W64(0, U32.add(lo, 5)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a4, H.W64(0, U32.add(lo, 4)), ea4), wasm_inc_step(lo, 4, c4, c5, {==}))
  +ea6: {a6 == H.W64(0, U32.add(lo, 6)) : Word(64n)} =
    Equal.trans(Word(64n), a6, Word.inc(64n, H.W64(0, U32.add(lo, 5))), H.W64(0, U32.add(lo, 6)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a5, H.W64(0, U32.add(lo, 5)), ea5), wasm_inc_step(lo, 5, c5, c6, {==}))
  +ea7: {a7 == H.W64(0, U32.add(lo, 7)) : Word(64n)} =
    Equal.trans(Word(64n), a7, Word.inc(64n, H.W64(0, U32.add(lo, 6))), H.W64(0, U32.add(lo, 7)),
      Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), a6, H.W64(0, U32.add(lo, 6)), ea6), wasm_inc_step(lo, 6, c6, hnc7, {==}))
  +ew = of_bytes8.cat(b0, b1, b2, b3, b4, b5, b6, b7)
  %Equal.sym(Word(64n), XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7),
    Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3,
      Sd.Word.cat(8n, 24n, b4, Sd.Word.cat(8n, 16n, b5, Sd.Word.cat(8n, 8n, b6, Sd.Word.cat(8n, 0n, b7, WNil{})))))))), ew) :
    St.MemBytes(XM.Bytes.write_list([b0, b1, b2, b3, b4, b5, b6, b7], xbytes, x0), hi_base, WmM.Wasm.Bytes.write(8n, False{}, a0, wbytes, _))
  mem_bytes.store64.step(xbytes, hi_base, wbytes, lo, b0, b1, b2, b3, b4, b5, b6, b7, mb, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ea1, ea2, ea3, ea4, ea5, ea6, ea7)

def mem_bytes.store64.u(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32, +w: Word(64n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  St.MemBytes(St.Bytes.store64(xbytes, H.W64(hi_base, lo), w), hi_base, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes, w)):
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (ew, et) = r8
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), [b0, b1, b2, b3, b4, b5, b6, b7], et) :
    St.MemBytes(XM.Bytes.write_list(_, xbytes, H.W64(hi_base, lo)), hi_base, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes, w))
  %ew : St.MemBytes(XM.Bytes.write_list([b0, b1, b2, b3, b4, b5, b6, b7], xbytes, H.W64(hi_base, lo)), hi_base, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes, _))
  mem_bytes.store64.go(xbytes, hi_base, wbytes, lo, b0, b1, b2, b3, b4, b5, b6, b7, mb, hnc7)

def mem_bytes.store64(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +lo: U32, +w: Word(64n),
  mb: St.MemBytes(xbytes, hi_base, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  St.MemBytes(St.Bytes.store64(xbytes, H.W64(hi_base, lo), w), hi_base, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wbytes, w)):
  mem_bytes.store64.u(xbytes, hi_base, wbytes, lo, w, mb, hnc7, St.w64.bytes8(w))

# 6. SlotAddr / Neg8 / sext32 correspondence with Object/impl.bend
# ----------------------------------------------------------------

def SlotAddr(rbp: Word(64n), +slot: U32) -> Word(64n):
  Word.sub(64n, rbp, H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n)))

def Neg8(+slot: U32) -> Word(64n):
  H.W64(Ob.Neg8.hi(slot), Ob.Neg8.lo(slot))

def out.sub.zero.cf(n: Nat, w: Word(n)) -> {W.out(n, Word.zero(n), w, True{}, False{}) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: out.sub.zero.cf(p, t)
    case 1n++p WCon{True{}, +t}: out.sub.zero.cf(p, t)

def out.sub.zero.eq(n: Nat, w: Word(n)) -> {W.out(n, Word.zero(n), w, True{}, True{}) == W.is_zero(n, w) : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: out.sub.zero.eq(p, t)
    case 1n++p WCon{True{}, +t}: out.sub.zero.cf(p, t)

def adc.sub.ff(n: Nat, w: Word(n)) -> {Word.adc(n, Word.zero(n), w, True{}, False{}) == Word.sub(n, W.ones(n), w) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, Word.zero(p), t, True{}, False{}), Word.sub(p, W.ones(p), t), adc.sub.ff(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), t, True{}, False{}), Word.sub(p, W.ones(p), t), adc.sub.ff(p, t))

def u32.sub.bits(a: U32, b: U32) -> {H.bits(U32.sub(a, b)) == Word.sub(32n, H.bits(a), H.bits(b)) : Word(32n)}:
  match a b:
    case U32{_} U32{_}: {==}

def u32.is_zero.false.w(u: U32, z: Bool, ez: {W.is_zero(32n, H.bits(u)) == z : Bool},
  hf: {U32.is_zero(u) == False{} : Bool}) -> {z == False{} : Bool}:
  match u z:
    case U32{+w} False{}: {==}
    case U32{+w} True{}:
      +ew = W.zero.eq(32n, w, ez)
      K.ft({True{} == False{} : Bool},
        (%ew : {U32.is_zero(U32{_}) == False{} : Bool}; hf))

def neg8.is_neg.if(z: Bool, +s: U32, +ez: {U32.is_zero(U32.shln(s, 3n)) == z : Bool}) ->
  {Neg8(s) == Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(s, 29n), U32.shln(s, 3n))) : Word(64n)}:
  match z:
    case True{}:
      +lo = U32.shln(s, 3n)
      +hi = U32.shrn(s, 29n)
      %Equal.sym(Bool, U32.is_zero(lo), True{}, ez) :
        {H.W64(Ob.If.u32(_, u => U32.sub(0, hi), u => U32.sub(4294967295, hi)), U32.sub(0, lo)) ==
         Word.sub(64n, Word.zero(64n), H.W64(hi, lo)) : Word(64n)}
      +el0: {lo == 0 : U32} = Q.eq.of(lo, 0, ez)
      %Equal.sym(U32, lo, 0, el0) :
        {H.W64(U32.sub(0, hi), U32.sub(0, _)) == Word.sub(64n, Word.zero(64n), H.W64(hi, _)) : Word(64n)}
      Equal.sym(Word(64n), Word.sub(64n, Word.zero(64n), H.W64(hi, 0)), H.W64(U32.sub(0, hi), 0),
        Equal.trans(Word(64n),
          Word.adc(64n, Sd.Word.cat(32n, 32n, Word.zero(32n), Word.zero(32n)), Sd.Word.cat(32n, 32n, Word.zero(32n), H.bits(hi)), True{}, True{}),
          Sd.Word.cat(32n, 32n, Word.zero(32n), Word.sub(32n, Word.zero(32n), H.bits(hi))),
          H.W64(U32.sub(0, hi), 0),
          W.adc.cat(32n, 32n, Word.zero(32n), Word.zero(32n), Word.zero(32n), H.bits(hi), True{}, True{}),
          Equal.cong(Word(32n), Word(64n), q => Sd.Word.cat(32n, 32n, Word.zero(32n), q),
            Word.sub(32n, Word.zero(32n), H.bits(hi)), H.bits(U32.sub(0, hi)),
            Equal.sym(Word(32n), H.bits(U32.sub(0, hi)), Word.sub(32n, Word.zero(32n), H.bits(hi)), u32.sub.bits(0, hi)))))
    case False{}:
      +lo = U32.shln(s, 3n)
      +hi = U32.shrn(s, 29n)
      %Equal.sym(Bool, U32.is_zero(lo), False{}, ez) :
        {H.W64(Ob.If.u32(_, u => U32.sub(0, hi), u => U32.sub(4294967295, hi)), U32.sub(0, lo)) ==
         Word.sub(64n, Word.zero(64n), H.W64(hi, lo)) : Word(64n)}
      +ezw = u32.is_zero.false.w(lo, W.is_zero(32n, H.bits(lo)), {==}, ez)
      +hof = Equal.trans(Bool, W.out(32n, Word.zero(32n), H.bits(lo), True{}, True{}), W.is_zero(32n, H.bits(lo)), False{},
        out.sub.zero.eq(32n, H.bits(lo)), ezw)
      Equal.sym(Word(64n), Word.sub(64n, Word.zero(64n), H.W64(hi, lo)), H.W64(U32.sub(4294967295, hi), U32.sub(0, lo)),
        Equal.trans(Word(64n),
          Word.adc(64n, Sd.Word.cat(32n, 32n, Word.zero(32n), Word.zero(32n)), Sd.Word.cat(32n, 32n, H.bits(lo), H.bits(hi)), True{}, True{}),
          Sd.Word.cat(32n, 32n, Word.adc(32n, Word.zero(32n), H.bits(lo), True{}, True{}),
            Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, W.out(32n, Word.zero(32n), H.bits(lo), True{}, True{}))),
          H.W64(U32.sub(4294967295, hi), U32.sub(0, lo)),
          W.adc.cat(32n, 32n, Word.zero(32n), H.bits(lo), Word.zero(32n), H.bits(hi), True{}, True{}),
          (%Equal.sym(Bool, W.out(32n, Word.zero(32n), H.bits(lo), True{}, True{}), False{}, hof) :
            {Sd.Word.cat(32n, 32n, Word.sub(32n, Word.zero(32n), H.bits(lo)), Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, _)) ==
             H.W64(U32.sub(4294967295, hi), U32.sub(0, lo)) : Word(64n)};
           Equal.trans(Word(64n),
             Sd.Word.cat(32n, 32n, Word.sub(32n, Word.zero(32n), H.bits(lo)), Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, False{})),
             Sd.Word.cat(32n, 32n, H.bits(U32.sub(0, lo)), Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, False{})),
             H.W64(U32.sub(4294967295, hi), U32.sub(0, lo)),
             Equal.cong(Word(32n), Word(64n), q => Sd.Word.cat(32n, 32n, q, Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, False{})),
               Word.sub(32n, Word.zero(32n), H.bits(lo)), H.bits(U32.sub(0, lo)),
               Equal.sym(Word(32n), H.bits(U32.sub(0, lo)), Word.sub(32n, Word.zero(32n), H.bits(lo)), u32.sub.bits(0, lo))),
             Equal.cong(Word(32n), Word(64n), q => Sd.Word.cat(32n, 32n, H.bits(U32.sub(0, lo)), q),
               Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, False{}), H.bits(U32.sub(4294967295, hi)),
               Equal.trans(Word(32n), Word.adc(32n, Word.zero(32n), H.bits(hi), True{}, False{}),
                 Word.sub(32n, W.ones(32n), H.bits(hi)), H.bits(U32.sub(4294967295, hi)),
                 adc.sub.ff(32n, H.bits(hi)),
                 Equal.sym(Word(32n), H.bits(U32.sub(4294967295, hi)), Word.sub(32n, W.ones(32n), H.bits(hi)), u32.sub.bits(4294967295, hi))))))))

def neg8.is_neg(+s: U32) -> {Neg8(s) == Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(s, 29n), U32.shln(s, 3n))) : Word(64n)}:
  neg8.is_neg.if(U32.is_zero(U32.shln(s, 3n)), s, {==})

# 7. Machine invariants: GlobRel, FnTable, LocalsRel, StackRel, FrameRel, RunInv
# -------------------------------------------------------------------------------

def Val64.opt(mv: Maybe<&2, Sx.Wasm.Value>) -> Word(64n):
  match mv:
    case None{}: Word.zero(64n)
    case Some{v}: St.Val64(v)

# Globals in [r15+0..56], plus page counts [r15+64..72], num_funcs [r15+80], argc [r15+88], grow ptrs [r15+96..104]
def GlobRel(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n)) -> Data:
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 0)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 8)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 16)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 24)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 32)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 40)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 48)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 56)) == Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 64)) == p0 : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 72)) == p1 : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 80)) == H.W64(0, nf) : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 88)) == argc : Word(64n)},
  K.P2({St.Bytes.load64(xbytes, H.W64(256, 96)) == St.Grow.va() : Word(64n)},
       {St.Bytes.load64(xbytes, H.W64(256, 104)) == St.FlatGrow.va() : Word(64n)})))))))))))))

# Function table entry i at FnTab.va() + 16*i
def FnEntry(+xbytes: XM.Bytes, +i: U32, +va: Word(64n), +arity: U32) -> Data:
  +off = U32.shln(i, 4n)
  K.P2({St.Bytes.load64(xbytes, H.W64(256, U32.add(1048576, off))) == va : Word(64n)},
       {St.Bytes.load64(xbytes, H.W64(256, U32.add(1048576, U32.add(off, 8)))) == H.W64(0, arity) : Word(64n)})

# Value in virtual stack slot d (regs 0..7 for d < 8, [rbp - 8*Spill.slot(ctx, d)] for d >= 8)
def SlotVal(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32) -> Word(64n):
  Bool.pick(Word(64n), U32.is_lt(d, 8),
    XE.Regs.get(rs, Ob.Slot.reg(d)),
    St.Bytes.load64(xbytes, SlotAddr(rbp, Ob.Spill.slot(ctx, d))))

# Locals correspondence (index i..i+len-1 at [rbp - 8*(i+1)])
def LocalsRel(+xbytes: XM.Bytes, +rbp: Word(64n), +i: U32, locs: List<&2, Sx.Wasm.Value>) -> Data:
  match locs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2({St.Bytes.load64(xbytes, SlotAddr(rbp, Ob.Local.slot(i))) == St.Val64(v) : Word(64n)},
           LocalsRel(xbytes, rbp, U32.inc(i), rest))

# Operand stack correspondence (top of EmitVM stack at head -> slot len(rest))
def StackRel(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>) -> Data:
  match stk:
    case Nil{}: Unit
    case Con{v, +rest}:
      K.P2({SlotVal(rs, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == St.Val64(v) : Word(64n)},
           StackRel(rs, xbytes, rbp, ctx, rest))

# Pinned machine registers invariant
def PinnedRegs(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n)) -> Data:
  K.P2({XE.Regs.get(rs, 4) == rsp : Word(64n)},
  K.P2({XE.Regs.get(rs, 5) == rbp : Word(64n)},
  K.P2({XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  K.P2({XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  K.P2({XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
       {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)})))))

# 8. Unaligned 8-byte store preservation (Heap / Flat stores with carry(lo, 7) == False)
# --------------------------------------------------------------------------------------

def hi_ne_base8.no_carry(+hb: U32, +lo: U32, +other_hb: U32,
  +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hne: {U32.is_eq(hb, other_hb) == False{} : Bool}) ->
  HiNeBase(8n, H.W64(hb, lo), other_hb):
  +a = H.W64(hb, lo)
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +c1 = carry.mono(lo, 1, hnc7, {==})
  +c2 = carry.mono(lo, 2, hnc7, {==})
  +c3 = carry.mono(lo, 3, hnc7, {==})
  +c4 = carry.mono(lo, 4, hnc7, {==})
  +c5 = carry.mono(lo, 5, hnc7, {==})
  +c6 = carry.mono(lo, 6, hnc7, {==})
  +h0: {U32.is_eq(St.Hi(a), other_hb) == False{} : Bool} =
    (%Equal.sym(U32, St.Hi(a), hb, H.hi.of(hb, lo)) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h1: {U32.is_eq(St.Hi(a1), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), a1, H.W64(hb, U32.add(lo, 1)), w64.add_k.no_carry(hb, lo, 1, c1)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 1))), hb, H.hi.of(hb, U32.add(lo, 1))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h2: {U32.is_eq(St.Hi(a2), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), St.add.nat.eq(2n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 2)), H.W64(hb, U32.add(lo, 2)), w64.add_k.no_carry(hb, lo, 2, c2)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 2))), hb, H.hi.of(hb, U32.add(lo, 2))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h3: {U32.is_eq(St.Hi(a3), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), St.add.nat.eq(3n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 3)), H.W64(hb, U32.add(lo, 3)), w64.add_k.no_carry(hb, lo, 3, c3)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 3))), hb, H.hi.of(hb, U32.add(lo, 3))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h4: {U32.is_eq(St.Hi(a4), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), St.add.nat.eq(4n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 4)), H.W64(hb, U32.add(lo, 4)), w64.add_k.no_carry(hb, lo, 4, c4)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 4))), hb, H.hi.of(hb, U32.add(lo, 4))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h5: {U32.is_eq(St.Hi(a5), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), St.add.nat.eq(5n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 5)), H.W64(hb, U32.add(lo, 5)), w64.add_k.no_carry(hb, lo, 5, c5)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 5))), hb, H.hi.of(hb, U32.add(lo, 5))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h6: {U32.is_eq(St.Hi(a6), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), St.add.nat.eq(6n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 6)), H.W64(hb, U32.add(lo, 6)), w64.add_k.no_carry(hb, lo, 6, c6)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 6))), hb, H.hi.of(hb, U32.add(lo, 6))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  +h7: {U32.is_eq(St.Hi(a7), other_hb) == False{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), St.add.nat.eq(7n, a)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 7)), H.W64(hb, U32.add(lo, 7)), w64.add_k.no_carry(hb, lo, 7, hnc7)) : {U32.is_eq(St.Hi(_), other_hb) == False{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 7))), hb, H.hi.of(hb, U32.add(lo, 7))) : {U32.is_eq(_, other_hb) == False{} : Bool}; hne)
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))))

def mem_bytes.store64.no_carry_other.u(+xbytes: XM.Bytes, +hb: U32, +lo: U32, +other_hb: U32, +wbytes: WmM.Wasm.Bytes, +w: Word(64n),
  mb: St.MemBytes(xbytes, other_hb, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hne: {U32.is_eq(hb, other_hb) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  St.MemBytes(St.Bytes.store64(xbytes, H.W64(hb, lo), w), other_hb, wbytes):
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : St.MemBytes(XM.Bytes.write_list(_, xbytes, H.W64(hb, lo)), other_hb, wbytes)
  mem_bytes.write_list_other(bs, xbytes, other_hb, wbytes, H.W64(hb, lo), mb, hi_ne_base8.no_carry(hb, lo, other_hb, hnc7, hne))

def mem_bytes.store64.no_carry_other(+xbytes: XM.Bytes, +hb: U32, +lo: U32, +other_hb: U32, +wbytes: WmM.Wasm.Bytes, +w: Word(64n),
  mb: St.MemBytes(xbytes, other_hb, wbytes), +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hne: {U32.is_eq(hb, other_hb) == False{} : Bool}) ->
  St.MemBytes(St.Bytes.store64(xbytes, H.W64(hb, lo), w), other_hb, wbytes):
  mem_bytes.store64.no_carry_other.u(xbytes, hb, lo, other_hb, wbytes, w, mb, hnc7, hne, St.w64.bytes8(w))

def ge256_8.no_carry(+hb: U32, +lo: U32, +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hge: {U32.is_le(256, hb) == True{} : Bool}) ->
  St.Ge256(8n, H.W64(hb, lo)):
  +a = H.W64(hb, lo)
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +c1 = carry.mono(lo, 1, hnc7, {==})
  +c2 = carry.mono(lo, 2, hnc7, {==})
  +c3 = carry.mono(lo, 3, hnc7, {==})
  +c4 = carry.mono(lo, 4, hnc7, {==})
  +c5 = carry.mono(lo, 5, hnc7, {==})
  +c6 = carry.mono(lo, 6, hnc7, {==})
  +h0: {U32.is_le(256, St.Hi(a)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(a), hb, H.hi.of(hb, lo)) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h1: {U32.is_le(256, St.Hi(a1)) == True{} : Bool} =
    (%Equal.sym(Word(64n), a1, H.W64(hb, U32.add(lo, 1)), w64.add_k.no_carry(hb, lo, 1, c1)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 1))), hb, H.hi.of(hb, U32.add(lo, 1))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h2: {U32.is_le(256, St.Hi(a2)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), St.add.nat.eq(2n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 2)), H.W64(hb, U32.add(lo, 2)), w64.add_k.no_carry(hb, lo, 2, c2)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 2))), hb, H.hi.of(hb, U32.add(lo, 2))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h3: {U32.is_le(256, St.Hi(a3)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), St.add.nat.eq(3n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 3)), H.W64(hb, U32.add(lo, 3)), w64.add_k.no_carry(hb, lo, 3, c3)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 3))), hb, H.hi.of(hb, U32.add(lo, 3))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h4: {U32.is_le(256, St.Hi(a4)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), St.add.nat.eq(4n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 4)), H.W64(hb, U32.add(lo, 4)), w64.add_k.no_carry(hb, lo, 4, c4)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 4))), hb, H.hi.of(hb, U32.add(lo, 4))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h5: {U32.is_le(256, St.Hi(a5)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), St.add.nat.eq(5n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 5)), H.W64(hb, U32.add(lo, 5)), w64.add_k.no_carry(hb, lo, 5, c5)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 5))), hb, H.hi.of(hb, U32.add(lo, 5))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h6: {U32.is_le(256, St.Hi(a6)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), St.add.nat.eq(6n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 6)), H.W64(hb, U32.add(lo, 6)), w64.add_k.no_carry(hb, lo, 6, c6)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 6))), hb, H.hi.of(hb, U32.add(lo, 6))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  +h7: {U32.is_le(256, St.Hi(a7)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), St.add.nat.eq(7n, a)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, 7)), H.W64(hb, U32.add(lo, 7)), w64.add_k.no_carry(hb, lo, 7, hnc7)) : {U32.is_le(256, St.Hi(_)) == True{} : Bool};
     %Equal.sym(U32, St.Hi(H.W64(hb, U32.add(lo, 7))), hb, H.hi.of(hb, U32.add(lo, 7))) : {U32.is_le(256, _) == True{} : Bool}; hge)
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))))

def code_same.store64.no_carry.u(+m: XM.Bytes, +m0: XM.Bytes, +hb: U32, +lo: U32, +w: Word(64n),
  cs: St.CodeSame(m, m0), +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hge: {U32.is_le(256, hb) == True{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  St.CodeSame(St.Bytes.store64(m, H.W64(hb, lo), w), m0):
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : St.CodeSame(XM.Bytes.write_list(_, m, H.W64(hb, lo)), m0)
  code_same.write_list(bs, m, m0, H.W64(hb, lo), cs, ge256_8.no_carry(hb, lo, hnc7, hge))

def code_same.store64.no_carry(+m: XM.Bytes, +m0: XM.Bytes, +hb: U32, +lo: U32, +w: Word(64n),
  cs: St.CodeSame(m, m0), +hnc7: {H.carry(lo, 7) == False{} : Bool},
  +hge: {U32.is_le(256, hb) == True{} : Bool}) ->
  St.CodeSame(St.Bytes.store64(m, H.W64(hb, lo), w), m0):
  code_same.store64.no_carry.u(m, m0, hb, lo, w, cs, hnc7, hge, St.w64.bytes8(w))

def hi_disj.of_ne_base(n: Nat, +a: Word(64n), +c: Word(64n), h: HiNeBase(n, a, St.Hi(c))) -> St.HiDisj(n, a, c):
  match n:
    case 0n: Unit{}
    case 1n+p:
      (h0, hr) = h
      (h0, hi_disj.of_ne_base(p, Word.add(64n, a, XW.U64.one()), c, hr))

def bytes.get.store64.no_carry_hi_ne.u(+m: XM.Bytes, +hb: U32, +lo: U32, +c: Word(64n), +w: Word(64n),
  +hnc7: {H.carry(lo, 7) == False{} : Bool}, +hne: {U32.is_eq(hb, St.Hi(c)) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  {XM.Bytes.get(St.Bytes.store64(m, H.W64(hb, lo), w), c) == XM.Bytes.get(m, c) : Word(8n)}:
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : {XM.Bytes.get(XM.Bytes.write_list(_, m, H.W64(hb, lo)), c) == XM.Bytes.get(m, c) : Word(8n)}
  St.write_list.hi_ne(bs, m, H.W64(hb, lo), c, hi_disj.of_ne_base(8n, H.W64(hb, lo), c, hi_ne_base8.no_carry(hb, lo, St.Hi(c), hnc7, hne)))

def bytes.get.store64.no_carry_hi_ne(+m: XM.Bytes, +hb: U32, +lo: U32, +c: Word(64n), +w: Word(64n),
  +hnc7: {H.carry(lo, 7) == False{} : Bool}, +hne: {U32.is_eq(hb, St.Hi(c)) == False{} : Bool}) ->
  {XM.Bytes.get(St.Bytes.store64(m, H.W64(hb, lo), w), c) == XM.Bytes.get(m, c) : Word(8n)}:
  bytes.get.store64.no_carry_hi_ne.u(m, hb, lo, c, w, hnc7, hne, St.w64.bytes8(w))

def load64.store64.no_carry_hi_ne(+m: XM.Bytes, +hb: U32, +lo: U32, +c: Word(64n), +w: Word(64n),
  +hnc7: {H.carry(lo, 7) == False{} : Bool}, +hc: St.Aligned8(c), +hne: {U32.is_eq(hb, St.Hi(c)) == False{} : Bool}) ->
  {St.Bytes.load64(St.Bytes.store64(m, H.W64(hb, lo), w), c) == St.Bytes.load64(m, c) : Word(64n)}:
  load64.eq_of_bytes(St.Bytes.store64(m, H.W64(hb, lo), w), m, c,
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, c, w, hnc7, hne),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.one()), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.one())), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, False{}, False{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(2n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(2n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, True{}, False{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(3n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(3n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, True{}, False{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(4n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(4n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, False{}, True{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(5n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(5n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, False{}, True{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(6n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(6n))), St.Hi(c), aligned8.add_k.hi(c, hc, False{}, True{}, True{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)),
    bytes.get.store64.no_carry_hi_ne(m, hb, lo, Word.add(64n, c, XW.U64.from_nat(7n)), w, hnc7,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(7n))), St.Hi(c), aligned8.add_k.hi(c, hc, True{}, True{}, True{})) : {U32.is_eq(hb, _) == False{} : Bool}; hne)))

# 9. SlotAddr / Neg8 / sext32 algebra
# -----------------------------------

def adc.sub_to_not(n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} _: {==}
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb} False{}:
      W.con.eq(p, True{}, Word.adc(p, ta, tb, True{}, False{}), Word.adc(p, ta, Word.not(p, tb), False{}, False{}), adc.sub_to_not(p, ta, tb, False{}))
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb} True{}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, True{}, True{}), Word.adc(p, ta, Word.not(p, tb), False{}, True{}), adc.sub_to_not(p, ta, tb, True{}))
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb} False{}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, True{}, False{}), Word.adc(p, ta, Word.not(p, tb), False{}, False{}), adc.sub_to_not(p, ta, tb, False{}))
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb} True{}:
      W.con.eq(p, True{}, Word.adc(p, ta, tb, True{}, False{}), Word.adc(p, ta, Word.not(p, tb), False{}, False{}), adc.sub_to_not(p, ta, tb, False{}))
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb} False{}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, True{}, True{}), Word.adc(p, ta, Word.not(p, tb), False{}, True{}), adc.sub_to_not(p, ta, tb, True{}))
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb} True{}:
      W.con.eq(p, True{}, Word.adc(p, ta, tb, True{}, True{}), Word.adc(p, ta, Word.not(p, tb), False{}, True{}), adc.sub_to_not(p, ta, tb, True{}))
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb} False{}:
      W.con.eq(p, True{}, Word.adc(p, ta, tb, True{}, False{}), Word.adc(p, ta, Word.not(p, tb), False{}, False{}), adc.sub_to_not(p, ta, tb, False{}))
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb} True{}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, True{}, True{}), Word.adc(p, ta, Word.not(p, tb), False{}, True{}), adc.sub_to_not(p, ta, tb, True{}))

def adc.true.is_inc(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.add(n, a, b)) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb}: {==}
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, False{}, True{}), Word.inc(p, Word.add(p, ta, tb)), adc.true.is_inc(p, ta, tb))
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb}:
      W.con.eq(p, False{}, Word.adc(p, ta, tb, False{}, True{}), Word.inc(p, Word.add(p, ta, tb)), adc.true.is_inc(p, ta, tb))
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb}: {==}

def sub.zero.is_inc_not(+n: Nat, +b: Word(n)) ->
  {Word.sub(n, Word.zero(n), b) == Word.inc(n, Word.not(n, b)) : Word(n)}:
  Equal.trans(Word(n), Word.adc(n, Word.zero(n), b, True{}, True{}),
    Word.adc(n, Word.zero(n), Word.not(n, b), False{}, True{}),
    Word.inc(n, Word.not(n, b)),
    adc.sub_to_not(n, Word.zero(n), b, True{}),
    Equal.trans(Word(n), Word.adc(n, Word.zero(n), Word.not(n, b), False{}, True{}),
      Word.inc(n, Word.add(n, Word.zero(n), Word.not(n, b))),
      Word.inc(n, Word.not(n, b)),
      adc.true.is_inc(n, Word.zero(n), Word.not(n, b)),
      Equal.cong(Word(n), Word(n), z => Word.inc(n, z), Word.add(n, Word.zero(n), Word.not(n, b)), Word.not(n, b),
        Equal.trans(Word(n), Word.add(n, Word.zero(n), Word.not(n, b)), Word.add(n, Word.not(n, b), Word.zero(n)), Word.not(n, b),
          St.adc.comm(n, Word.zero(n), Word.not(n, b), False{}), X.adc.zero(n, Word.not(n, b))))))

def add.neg.is_sub(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.add(n, a, Word.sub(n, Word.zero(n), b)) == Word.sub(n, a, b) : Word(n)}:
  Equal.trans(Word(n), Word.add(n, a, Word.sub(n, Word.zero(n), b)),
    Word.add(n, a, Word.inc(n, Word.not(n, b))), Word.sub(n, a, b),
    Equal.cong(Word(n), Word(n), z => Word.add(n, a, z), Word.sub(n, Word.zero(n), b), Word.inc(n, Word.not(n, b)), sub.zero.is_inc_not(n, b)),
    Equal.trans(Word(n), Word.add(n, a, Word.inc(n, Word.not(n, b))),
      Word.inc(n, Word.add(n, a, Word.not(n, b))), Word.sub(n, a, b),
      St.add.inc.r(n, a, Word.not(n, b)),
      Equal.trans(Word(n), Word.inc(n, Word.add(n, a, Word.not(n, b))),
        Word.adc(n, a, Word.not(n, b), False{}, True{}), Word.sub(n, a, b),
        Equal.sym(Word(n), Word.adc(n, a, Word.not(n, b), False{}, True{}), Word.inc(n, Word.add(n, a, Word.not(n, b))), adc.true.is_inc(n, a, Word.not(n, b))),
        Equal.sym(Word(n), Word.sub(n, a, b), Word.adc(n, a, Word.not(n, b), False{}, True{}), adc.sub_to_not(n, a, b, True{})))))

def slot_addr.neg8(+rbp: Word(64n), +slot: U32) ->
  {Word.add(64n, rbp, Neg8(slot)) == SlotAddr(rbp, slot) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, rbp, Neg8(slot)),
    Word.add(64n, rbp, Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n)))),
    SlotAddr(rbp, slot),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, rbp, z), Neg8(slot),
      Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n))), neg8.is_neg(slot)),
    add.neg.is_sub(64n, rbp, H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n))))

def slot_addr.aligned8(+rbp: Word(64n), +slot: U32, ha: St.Aligned8(rbp)) -> St.Aligned8(SlotAddr(rbp, slot)):
  aligned8.sub(rbp, H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n)), ha, aligned8.of_shl3(U32.shrn(slot, 29n), slot))

# 10. Wasm.Mem.fits -> no-carry bounds on 32-bit offsets
# ------------------------------------------------------

def seq.eq.r(c: Cmp) -> {W.seq(c, EQ{}) == c : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def shl16.le_pow32(+p: Word(64n), +hp: XMm.PagesOk(p)) ->
  {XW.U64.le_u(XMm.Shl16(p), H.W64(1, 0)) == True{} : Bool}:
  +h80: {Cmp.is_le(Word.cmp(80n, WmM.Wasm.Mem.size_bytes(p), WmM.Wasm.Mem.size_bytes(H.W64(0, 65536)))) == True{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(80n, WmM.Wasm.Mem.size_bytes(p), WmM.Wasm.Mem.size_bytes(H.W64(0, 65536))),
       W.seq(Word.cmp(64n, p, H.W64(0, 65536)), Word.cmp(16n, Word.zero(16n), Word.zero(16n))),
       W.cmp.cat(16n, 64n, Word.zero(16n), Word.zero(16n), p, H.W64(0, 65536))) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(16n, Word.zero(16n), Word.zero(16n)), EQ{}, W.cmp.same(16n, Word.zero(16n))) :
       {Cmp.is_le(W.seq(Word.cmp(64n, p, H.W64(0, 65536)), _)) == True{} : Bool};
     %Equal.sym(Cmp, W.seq(Word.cmp(64n, p, H.W64(0, 65536)), EQ{}), Word.cmp(64n, p, H.W64(0, 65536)),
       seq.eq.r(Word.cmp(64n, p, H.W64(0, 65536)))) : {Cmp.is_le(_) == True{} : Bool}; hp)
  +es: {Sd.Word.pad(64n, 16n, XMm.Shl16(p)) == WmM.Wasm.Mem.size_bytes(p) : Word(80n)} = XMm.pad16.shl16(p, hp)
  +e1: {Sd.Word.pad(64n, 16n, H.W64(1, 0)) == WmM.Wasm.Mem.size_bytes(H.W64(0, 65536)) : Word(80n)} = {==}
  (%XMm.cmp.pad16(XMm.Shl16(p), H.W64(1, 0)) : {Cmp.is_le(_) == True{} : Bool};
   %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, XMm.Shl16(p)), WmM.Wasm.Mem.size_bytes(p), es) :
     {Cmp.is_le(Word.cmp(80n, _, Sd.Word.pad(64n, 16n, H.W64(1, 0)))) == True{} : Bool};
   %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, H.W64(1, 0)), WmM.Wasm.Mem.size_bytes(H.W64(0, 65536)), e1) :
     {Cmp.is_le(Word.cmp(80n, WmM.Wasm.Mem.size_bytes(p), _)) == True{} : Bool}; h80)

def cmp.lt.le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

def cmp.trans.lt_le.go(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n), bc: Cmp,
  ebc: {Word.cmp(n, b, c) == bc : Cmp},
  hab: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool},
  hbc: {Cmp.is_le(bc) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}:
  match bc:
    case LT{}:
      XMm.cmp.trans.le_lt(n, a, b, c, cmp.lt.le(Word.cmp(n, a, b), hab),
        (%Equal.sym(Cmp, Word.cmp(n, b, c), LT{}, ebc) : {Cmp.is_lt(_) == True{} : Bool}; {==}))
    case EQ{}:
      +eb = W.eq.word(n, b, c, ebc)
      %eb : {Cmp.is_lt(Word.cmp(n, a, _)) == True{} : Bool}
      hab
    case GT{}: K.ff({Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}, hbc)

def cmp.trans.lt_le(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  hab: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool},
  hbc: {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}:
  cmp.trans.lt_le.go(n, a, b, c, Word.cmp(n, b, c), {==}, hab, hbc)

def cmp.trans.le.go(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n), bc: Cmp,
  ebc: {Word.cmp(n, b, c) == bc : Cmp},
  hab: {Cmp.is_le(Word.cmp(n, a, b)) == True{} : Bool},
  hbc: {Cmp.is_le(bc) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(n, a, c)) == True{} : Bool}:
  match bc:
    case LT{}:
      cmp.lt.le(Word.cmp(n, a, c),
        XMm.cmp.trans.le_lt(n, a, b, c, hab,
          (%Equal.sym(Cmp, Word.cmp(n, b, c), LT{}, ebc) : {Cmp.is_lt(_) == True{} : Bool}; {==})))
    case EQ{}:
      +eb = W.eq.word(n, b, c, ebc)
      %eb : {Cmp.is_le(Word.cmp(n, a, _)) == True{} : Bool}
      hab
    case GT{}: K.ff({Cmp.is_le(Word.cmp(n, a, c)) == True{} : Bool}, hbc)

def cmp.trans.le(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  hab: {Cmp.is_le(Word.cmp(n, a, b)) == True{} : Bool},
  hbc: {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(n, a, c)) == True{} : Bool}:
  cmp.trans.le.go(n, a, b, c, Word.cmp(n, b, c), {==}, hab, hbc)

def lt.zero.gt_tail(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(W.seq(c, GT{})) == False{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: {==}
    case GT{}: {==}

def lt.zero.false(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(1n+p, WCon{False{}, t}, Word.zero(1n+p)), W.seq(Word.cmp(p, t, Word.zero(p)), EQ{}),
        W.cmp.cat(1n, p, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, t, Word.zero(p))) : {Cmp.is_lt(_) == False{} : Bool}
      %Equal.sym(Cmp, W.seq(Word.cmp(p, t, Word.zero(p)), EQ{}), Word.cmp(p, t, Word.zero(p)), seq.eq.r(Word.cmp(p, t, Word.zero(p)))) :
        {Cmp.is_lt(_) == False{} : Bool}
      lt.zero.false(p, t)
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Cmp, Word.cmp(1n+p, WCon{True{}, t}, Word.zero(1n+p)), W.seq(Word.cmp(p, t, Word.zero(p)), GT{}),
        W.cmp.cat(1n, p, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, t, Word.zero(p))) : {Cmp.is_lt(_) == False{} : Bool}
      lt.zero.gt_tail(Word.cmp(p, t, Word.zero(p)), lt.zero.false(p, t))

def u64.lt_pow32.hi_zero(+x: Word(64n), +h: {Cmp.is_lt(Word.cmp(64n, x, H.W64(1, 0))) == True{} : Bool}) ->
  {St.Hi(x) == 0 : U32}:
  +e = XMm.w64.cmp.hi(x, H.W64(1, 0))
  +hle: {Cmp.is_le(Word.cmp(64n, x, H.W64(1, 0))) == True{} : Bool} = cmp.lt.le(Word.cmp(64n, x, H.W64(1, 0)), h)
  +hl: {U32.is_le(St.Hi(x), 1) == True{} : Bool} =
    seq.le.hi(Word.cmp(32n, H.bits(St.Hi(x)), H.bits(1)), Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n)),
      (%e : {Cmp.is_le(_) == True{} : Bool}; hle))
  +hlt: {U32.is_lt(St.Hi(x), 1) == True{} : Bool} =
    XMm.bit1.elim(u => {St.Hi(x) == u : U32} -> {U32.is_lt(u, 1) == True{} : Bool}, St.Hi(x), hl,
      _ => {==},
      eq1 =>
        +c0: {Cmp.is_lt(Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n))) == True{} : Bool} =
          (%W.cmp.same(32n, H.bits(1)) : {Cmp.is_lt(W.seq(_, Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n)))) == True{} : Bool};
           %eq1 : {Cmp.is_lt(W.seq(Word.cmp(32n, H.bits(_), H.bits(1)), Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n)))) == True{} : Bool};
           %e : {Cmp.is_lt(_) == True{} : Bool}; h)
        K.ff({U32.is_lt(1, 1) == True{} : Bool},
          Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n))), True{},
            Equal.sym(Bool, Cmp.is_lt(Word.cmp(32n, H.bits(St.Lo(x)), Word.zero(32n))), False{},
              lt.zero.false(32n, H.bits(St.Lo(x)))), c0)))({==})
  XMm.bit1.elim(u => {U32.is_lt(u, 1) == True{} : Bool} -> {u == 0 : U32}, St.Hi(x), hl,
    _ => {==},
    hf => K.ff({1 == 0 : U32}, hf))(hlt)

def fits.sum_le_pow32(+p: Word(64n), +a: U32, +off: U32, +k: U32,
  +hp: XMm.PagesOk(p),
  +hf: {WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) == True{} : Bool}) ->
  {XW.U64.le_u(Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)), H.W64(1, 0)) == True{} : Bool}:
  +ha1: {U32.is_le(St.Hi(H.W64(0, a)), 1) == True{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(0, a)), 0, H.hi.of(0, a)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +ho1: {U32.is_le(St.Hi(H.W64(0, off)), 1) == True{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(0, off)), 0, H.hi.of(0, off)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +hk1: {U32.is_le(St.Hi(H.W64(0, k)), 1) == True{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(0, k)), 0, H.hi.of(0, k)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +e1: {Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))) ==
        Sd.Word.pad(64n, 16n, Word.add(64n, H.W64(0, a), H.W64(0, off))) : Word(80n)} =
    XMm.pad16.add(H.W64(0, a), H.W64(0, off), ha1, ho1)
  +hs2: {U32.is_le(St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, off))), 1) == True{} : Bool} = XMm.sum2.hi_le1(a, off)
  +e2: {Word.add(80n, Sd.Word.pad(64n, 16n, Word.add(64n, H.W64(0, a), H.W64(0, off))), WmM.Wasm.Mem.wide(H.W64(0, k))) ==
        Sd.Word.pad(64n, 16n, Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k))) : Word(80n)} =
    XMm.pad16.add(Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k), hs2, hk1)
  +hle_p: {XW.U64.le_u(Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)), XMm.Shl16(p)) == True{} : Bool} =
    (%XMm.cmp.pad16(Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)), XMm.Shl16(p)) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, XMm.Shl16(p)), WmM.Wasm.Mem.size_bytes(p), XMm.pad16.shl16(p, hp)) :
       {Cmp.is_le(Word.cmp(80n, Sd.Word.pad(64n, 16n, Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k))), _)) == True{} : Bool};
     %e2 : {Cmp.is_le(Word.cmp(80n, _, WmM.Wasm.Mem.size_bytes(p))) == True{} : Bool};
     %e1 : {Cmp.is_le(Word.cmp(80n, Word.add(80n, _, WmM.Wasm.Mem.wide(H.W64(0, k))), WmM.Wasm.Mem.size_bytes(p))) == True{} : Bool}; hf)
  cmp.trans.le(64n, Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)), XMm.Shl16(p), H.W64(1, 0), hle_p, shl16.le_pow32(p, hp))

def carry.false.of_plus0(c: Bool, h: {H.plus(0, 0, c) == 0 : U32}) -> {c == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}:
      K.ff({True{} == False{} : Bool},
        Equal.cong(U32, Bool, z => U32.is_zero(z), H.plus(0, 0, True{}), 0, h))

def carry.false.of_sum_hi_zero(+a: U32, +b: U32, hz: {St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))) == 0 : U32}) ->
  {H.carry(a, b) == False{} : Bool}:
  +e1: {St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))) == H.plus(0, 0, H.carry(a, b)) : U32} =
    Equal.trans(U32, St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))),
      St.Hi(H.W64(H.plus(0, 0, H.carry(a, b)), U32.add(a, b))), H.plus(0, 0, H.carry(a, b)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.add(64n, H.W64(0, a), H.W64(0, b)), H.W64(H.plus(0, 0, H.carry(a, b)), U32.add(a, b)), H.add(0, a, 0, b)),
      H.hi.of(H.plus(0, 0, H.carry(a, b)), U32.add(a, b)))
  +e2: {H.plus(0, 0, H.carry(a, b)) == 0 : U32} =
    Equal.trans(U32, H.plus(0, 0, H.carry(a, b)), St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))), 0,
      Equal.sym(U32, St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))), H.plus(0, 0, H.carry(a, b)), e1), hz)
  carry.false.of_plus0(H.carry(a, b), e2)

def full.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {N.full(Nat.add(n, m), Sd.Word.cat(n, m, a, b)) == Bool.and(N.full(n, a), N.full(m, b)) : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, _}: {==}
    case 1n++p WCon{True{}, +t}: full.cat(p, m, t, b)

def full64.false_of_hi_le2(+x: Word(64n), h: {U32.is_le(St.Hi(x), 2) == True{} : Bool}) ->
  {N.full(64n, x) == False{} : Bool}:
  +hfhi: {N.full(32n, H.bits(St.Hi(x))) == False{} : Bool} =
    XMm.bit2.elim(u => {N.full(32n, H.bits(u)) == False{} : Bool}, St.Hi(x), h, {==}, {==}, {==})
  %W.cat.eta(32n, 32n, x) : {N.full(64n, _) == False{} : Bool}
  Equal.trans(Bool,
    N.full(64n, Sd.Word.cat(32n, 32n, Sd.Word.low(32n, 32n, x), Sd.Word.high(32n, 32n, x))),
    Bool.and(N.full(32n, Sd.Word.low(32n, 32n, x)), N.full(32n, Sd.Word.high(32n, 32n, x))),
    False{},
    full.cat(32n, 32n, Sd.Word.low(32n, 32n, x), Sd.Word.high(32n, 32n, x)),
    (%Equal.sym(Bool, N.full(32n, Sd.Word.high(32n, 32n, x)), False{}, hfhi) :
      {Bool.and(N.full(32n, Sd.Word.low(32n, 32n, x)), _) == False{} : Bool};
     K.and.f(N.full(32n, Sd.Word.low(32n, 32n, x)))))

def full64.false_of_hi_le1(+x: Word(64n), h: {U32.is_le(St.Hi(x), 1) == True{} : Bool}) ->
  {N.full(64n, x) == False{} : Bool}:
  full64.false_of_hi_le2(x, XMm.bit1.elim(u => {U32.is_le(u, 2) == True{} : Bool}, St.Hi(x), h, {==}, {==}))

def fits.no_carry1(+p: Word(64n), +a: U32, +off: U32,
  +hp: XMm.PagesOk(p),
  +hf: {WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 1)) == True{} : Bool}) ->
  {H.carry(a, off) == False{} : Bool}:
  +s0 = Word.add(64n, H.W64(0, a), H.W64(0, off))
  +s1 = Word.add(64n, s0, H.W64(0, 1))
  +hle = fits.sum_le_pow32(p, a, off, 1, hp, hf)
  +e_inc: {Word.inc(64n, s0) == s1 : Word(64n)} =
    Equal.sym(Word(64n), Word.add(64n, s0, XW.U64.one()), Word.inc(64n, s0), St.add.one.is_inc(s0))
  +hfull: {N.full(64n, s0) == False{} : Bool} = full64.false_of_hi_le1(s0, XMm.sum2.hi_le1(a, off))
  +hlt1: {Cmp.is_lt(Word.cmp(64n, s0, s1)) == True{} : Bool} =
    (%e_inc : {Cmp.is_lt(Word.cmp(64n, s0, _)) == True{} : Bool};
     Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(64n, s0, Word.inc(64n, s0)), LT{}, XMm.word.lt.inc(64n, s0, hfull)))
  +hlt32: {Cmp.is_lt(Word.cmp(64n, s0, H.W64(1, 0))) == True{} : Bool} =
    cmp.trans.lt_le(64n, s0, s1, H.W64(1, 0), hlt1, hle)
  carry.false.of_sum_hi_zero(a, off, u64.lt_pow32.hi_zero(s0, hlt32))

def plus1.ne0(c: Bool, h: {H.plus(1, 0, c) == 0 : U32}) -> Empty:
  match c:
    case False{}:
      K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_zero(z), H.plus(1, 0, False{}), 0, h))
    case True{}:
      K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_zero(z), H.plus(1, 0, True{}), 0, h))

def hi_zero.of_add_k(+x: Word(64n), +k: U32, hx: {U32.is_le(St.Hi(x), 1) == True{} : Bool},
  hz: {St.Hi(Word.add(64n, x, H.W64(0, k))) == 0 : U32}) -> {St.Hi(x) == 0 : U32}:
  XMm.bit1.elim(u => {St.Hi(x) == u : U32} -> {u == 0 : U32}, St.Hi(x), hx,
    _ => {==},
    eq1 =>
      +ex: {x == H.W64(1, St.Lo(x)) : Word(64n)} =
        Equal.trans(Word(64n), x, H.W64(St.Hi(x), St.Lo(x)), H.W64(1, St.Lo(x)),
          Equal.sym(Word(64n), H.W64(St.Hi(x), St.Lo(x)), x, W.cat.eta(32n, 32n, x)),
          Equal.cong(U32, Word(64n), z => H.W64(z, St.Lo(x)), St.Hi(x), 1, eq1))
      +eh: {H.plus(1, 0, H.carry(St.Lo(x), k)) == 0 : U32} =
        Equal.trans(U32, H.plus(1, 0, H.carry(St.Lo(x), k)), St.Hi(Word.add(64n, H.W64(1, St.Lo(x)), H.W64(0, k))), 0,
          Equal.sym(U32, St.Hi(Word.add(64n, H.W64(1, St.Lo(x)), H.W64(0, k))), H.plus(1, 0, H.carry(St.Lo(x), k)),
            Equal.trans(U32, St.Hi(Word.add(64n, H.W64(1, St.Lo(x)), H.W64(0, k))),
              St.Hi(H.W64(H.plus(1, 0, H.carry(St.Lo(x), k)), U32.add(St.Lo(x), k))), H.plus(1, 0, H.carry(St.Lo(x), k)),
              Equal.cong(Word(64n), U32, z => St.Hi(z), Word.add(64n, H.W64(1, St.Lo(x)), H.W64(0, k)),
                H.W64(H.plus(1, 0, H.carry(St.Lo(x), k)), U32.add(St.Lo(x), k)), H.add(1, St.Lo(x), 0, k)),
              H.hi.of(H.plus(1, 0, H.carry(St.Lo(x), k)), U32.add(St.Lo(x), k)))),
          (%ex : {St.Hi(Word.add(64n, _, H.W64(0, k))) == 0 : U32}; hz))
      Empty.absurd({1 == 0 : U32}, plus1.ne0(H.carry(St.Lo(x), k), eh)))({==})

def fits.no_carry8(+p: Word(64n), +a: U32, +off: U32,
  +hp: XMm.PagesOk(p),
  +hf: {WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool}) ->
  K.P2({H.carry(a, off) == False{} : Bool}, {H.carry(U32.add(a, off), 7) == False{} : Bool}):
  +s0 = Word.add(64n, H.W64(0, a), H.W64(0, off))
  +s7 = Word.add(64n, s0, H.W64(0, 7))
  +s8 = Word.add(64n, s0, H.W64(0, 8))
  +hle = fits.sum_le_pow32(p, a, off, 8, hp, hf)
  +e_inc: {Word.inc(64n, s7) == s8 : Word(64n)} =
    Equal.trans(Word(64n), Word.inc(64n, s7), Word.add(64n, s7, XW.U64.one()), s8,
      Equal.sym(Word(64n), Word.add(64n, s7, XW.U64.one()), Word.inc(64n, s7), St.add.one.is_inc(s7)),
      XMm.add64.assoc(s0, H.W64(0, 7), H.W64(0, 1)))
  +hlt7: {Cmp.is_lt(Word.cmp(64n, s7, H.W64(1, 0))) == True{} : Bool} =
    cmp.trans.lt_le(64n, s7, s8, H.W64(1, 0),
      (%e_inc : {Cmp.is_lt(Word.cmp(64n, s7, _)) == True{} : Bool};
       Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(64n, s7, Word.inc(64n, s7)), LT{},
         XMm.word.lt.inc(64n, s7, full64.false_of_hi_le2(s7, XMm.sum3.hi_le2(a, off, 7))))), hle)
  +hs07: {St.Hi(s7) == 0 : U32} = u64.lt_pow32.hi_zero(s7, hlt7)
  +hca_off: {H.carry(a, off) == False{} : Bool} =
    carry.false.of_sum_hi_zero(a, off, hi_zero.of_add_k(s0, 7, XMm.sum2.hi_le1(a, off), hs07))
  +hca_7: {H.carry(U32.add(a, off), 7) == False{} : Bool} =
    carry.false.of_sum_hi_zero(U32.add(a, off), 7,
      (%w64.add_k.no_carry(0, a, off, hca_off) : {St.Hi(Word.add(64n, _, H.W64(0, 7))) == 0 : U32}; hs07))
  (hca_off, hca_7)

# 11. Invariant preservation lemmas (GlobRel, FnEntry, LocalsRel, StackRel, PinnedRegs)
# -------------------------------------------------------------------------------------

def pinned.set_reg_other(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +r: U32, +v: Word(64n),
  hp: PinnedRegs(rs, rsp, rbp), +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  h4: {U32.is_eq(r, 4) == False{} : Bool}, h5: {U32.is_eq(r, 5) == False{} : Bool},
  h12: {U32.is_eq(r, 12) == False{} : Bool}, h13: {U32.is_eq(r, 13) == False{} : Bool},
  h14: {U32.is_eq(r, 14) == False{} : Bool}, h15: {U32.is_eq(r, 15) == False{} : Bool}) ->
  PinnedRegs(XE.Regs.set(rs, r, v), rsp, rbp):
  (p4, (p5, (p12, (p13, (p14, p15))))) = hp
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 4), XE.Regs.get(rs, 4), rsp, St.regs.get.set.ne(rs, r, 4, v, hr16, {==}, h4), p4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set.ne(rs, r, 5, v, hr16, {==}, h5), p5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set.ne(rs, r, 12, v, hr16, {==}, h12), p12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set.ne(rs, r, 13, v, hr16, {==}, h13), p13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set.ne(rs, r, 14, v, hr16, {==}, h14), p14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, r, v), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set.ne(rs, r, 15, v, hr16, {==}, h15), p15))))))

def pinned.set_rip(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +rip: Word(64n), hp: PinnedRegs(rs, rsp, rbp)) ->
  PinnedRegs(XE.Regs.set_rip(rs, rip), rsp, rbp):
  (p4, (p5, (p12, (p13, (p14, p15))))) = hp
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 4), XE.Regs.get(rs, 4), rsp, St.regs.get.set_rip(rs, 4, rip), p4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set_rip(rs, 5, rip), p5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set_rip(rs, 12, rip), p12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set_rip(rs, 13, rip), p13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip), p14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip), p15))))))

def pinned.set_flags(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +fl: XW.Flags, hp: PinnedRegs(rs, rsp, rbp)) ->
  PinnedRegs(XE.Regs.set_flags(rs, fl), rsp, rbp):
  (p4, (p5, (p12, (p13, (p14, p15))))) = hp
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 4), XE.Regs.get(rs, 4), rsp, St.regs.get.set_flags(rs, 4, fl), p4),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set_flags(rs, 5, fl), p5),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set_flags(rs, 12, fl), p12),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set_flags(rs, 13, fl), p13),
  (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_flags(rs, 14, fl), p14),
   Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_flags(rs, fl), 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_flags(rs, 15, fl), p15))))))

def glob_rel.store64.aligned_hi_ne(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +a: Word(64n), +w: Word(64n), hg: GlobRel(xbytes, gls, p0, p1, nf, argc),
  +ha: St.Aligned8(a), +hne: {U32.is_eq(St.Hi(a), 256) == False{} : Bool}) ->
  GlobRel(St.Bytes.store64(xbytes, a, w), gls, p0, p1, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnf, (gac, (gg, gfg))))))))))))) = hg
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 0)), St.Bytes.load64(xbytes, H.W64(256, 0)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), load64.store64.hi_ne(xbytes, a, H.W64(256, 0), w, ha, ({==}, ({==}, {==})), hne), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 8)), St.Bytes.load64(xbytes, H.W64(256, 8)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), load64.store64.hi_ne(xbytes, a, H.W64(256, 8), w, ha, ({==}, ({==}, {==})), hne), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 16)), St.Bytes.load64(xbytes, H.W64(256, 16)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), load64.store64.hi_ne(xbytes, a, H.W64(256, 16), w, ha, ({==}, ({==}, {==})), hne), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 24)), St.Bytes.load64(xbytes, H.W64(256, 24)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), load64.store64.hi_ne(xbytes, a, H.W64(256, 24), w, ha, ({==}, ({==}, {==})), hne), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 32)), St.Bytes.load64(xbytes, H.W64(256, 32)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), load64.store64.hi_ne(xbytes, a, H.W64(256, 32), w, ha, ({==}, ({==}, {==})), hne), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 40)), St.Bytes.load64(xbytes, H.W64(256, 40)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), load64.store64.hi_ne(xbytes, a, H.W64(256, 40), w, ha, ({==}, ({==}, {==})), hne), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 48)), St.Bytes.load64(xbytes, H.W64(256, 48)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), load64.store64.hi_ne(xbytes, a, H.W64(256, 48), w, ha, ({==}, ({==}, {==})), hne), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 56)), St.Bytes.load64(xbytes, H.W64(256, 56)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), load64.store64.hi_ne(xbytes, a, H.W64(256, 56), w, ha, ({==}, ({==}, {==})), hne), g7),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 64)), St.Bytes.load64(xbytes, H.W64(256, 64)), p0, load64.store64.hi_ne(xbytes, a, H.W64(256, 64), w, ha, ({==}, ({==}, {==})), hne), gp0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 72)), St.Bytes.load64(xbytes, H.W64(256, 72)), p1, load64.store64.hi_ne(xbytes, a, H.W64(256, 72), w, ha, ({==}, ({==}, {==})), hne), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 80)), St.Bytes.load64(xbytes, H.W64(256, 80)), H.W64(0, nf), load64.store64.hi_ne(xbytes, a, H.W64(256, 80), w, ha, ({==}, ({==}, {==})), hne), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 88)), St.Bytes.load64(xbytes, H.W64(256, 88)), argc, load64.store64.hi_ne(xbytes, a, H.W64(256, 88), w, ha, ({==}, ({==}, {==})), hne), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 96)), St.Bytes.load64(xbytes, H.W64(256, 96)), St.Grow.va(), load64.store64.hi_ne(xbytes, a, H.W64(256, 96), w, ha, ({==}, ({==}, {==})), hne), gg),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 104)), St.Bytes.load64(xbytes, H.W64(256, 104)), St.FlatGrow.va(), load64.store64.hi_ne(xbytes, a, H.W64(256, 104), w, ha, ({==}, ({==}, {==})), hne), gfg))))))))))))))

def glob_rel.store64.no_carry_hi_ne(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +hb: U32, +lo: U32, +w: Word(64n), hg: GlobRel(xbytes, gls, p0, p1, nf, argc),
  +hnc7: {H.carry(lo, 7) == False{} : Bool}, +hne: {U32.is_eq(hb, 256) == False{} : Bool}) ->
  GlobRel(St.Bytes.store64(xbytes, H.W64(hb, lo), w), gls, p0, p1, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnf, (gac, (gg, gfg))))))))))))) = hg
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 0)), St.Bytes.load64(xbytes, H.W64(256, 0)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 0), w, hnc7, ({==}, ({==}, {==})), hne), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 8)), St.Bytes.load64(xbytes, H.W64(256, 8)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 8), w, hnc7, ({==}, ({==}, {==})), hne), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 16)), St.Bytes.load64(xbytes, H.W64(256, 16)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 16), w, hnc7, ({==}, ({==}, {==})), hne), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 24)), St.Bytes.load64(xbytes, H.W64(256, 24)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 24), w, hnc7, ({==}, ({==}, {==})), hne), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 32)), St.Bytes.load64(xbytes, H.W64(256, 32)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 32), w, hnc7, ({==}, ({==}, {==})), hne), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 40)), St.Bytes.load64(xbytes, H.W64(256, 40)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 40), w, hnc7, ({==}, ({==}, {==})), hne), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 48)), St.Bytes.load64(xbytes, H.W64(256, 48)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 48), w, hnc7, ({==}, ({==}, {==})), hne), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 56)), St.Bytes.load64(xbytes, H.W64(256, 56)), Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 56), w, hnc7, ({==}, ({==}, {==})), hne), g7),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 64)), St.Bytes.load64(xbytes, H.W64(256, 64)), p0, load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 64), w, hnc7, ({==}, ({==}, {==})), hne), gp0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 72)), St.Bytes.load64(xbytes, H.W64(256, 72)), p1, load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 72), w, hnc7, ({==}, ({==}, {==})), hne), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 80)), St.Bytes.load64(xbytes, H.W64(256, 80)), H.W64(0, nf), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 80), w, hnc7, ({==}, ({==}, {==})), hne), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 88)), St.Bytes.load64(xbytes, H.W64(256, 88)), argc, load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 88), w, hnc7, ({==}, ({==}, {==})), hne), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 96)), St.Bytes.load64(xbytes, H.W64(256, 96)), St.Grow.va(), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 96), w, hnc7, ({==}, ({==}, {==})), hne), gg),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(hb, lo), w), H.W64(256, 104)), St.Bytes.load64(xbytes, H.W64(256, 104)), St.FlatGrow.va(), load64.store64.no_carry_hi_ne(xbytes, hb, lo, H.W64(256, 104), w, hnc7, ({==}, ({==}, {==})), hne), gfg))))))))))))))

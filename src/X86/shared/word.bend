import Base
import ../../Shared/shared.bend as Sd

# X86 64-bit Words & Flags
# ========================
#
# Pure 64-bit / 32-bit / 8-bit arithmetic and baseline x86-64 RFLAGS semantics
# (matching Rattle x86-model X86/Arith and X86/Sem/Cond).

type Flags is Data:
  Flags{zf: Bool, sf: Bool, cf: Bool, of: Bool}

type Cond is Data:
  Cond.e{}
  Cond.ne{}
  Cond.b{}
  Cond.be{}
  Cond.a{}
  Cond.ae{}
  Cond.l{}
  Cond.le{}
  Cond.g{}
  Cond.ge{}

def Flags.init() -> Flags:
  Flags{False{}, False{}, False{}, False{}}

# Word conversions
# ----------------

def U64.zero() -> Word(64n):
  Word.zero(64n)

def U64.one() -> Word(64n):
  Sd.Word.from_nat(64n, 1n)

def U64.from_nat(n: Nat) -> Word(64n):
  Sd.Word.from_nat(64n, n)

type DivRes is Data:
  DivRes{q: Word(64n), r: Word(64n)}

def U64.of_u8(b: Word(8n)) -> Word(64n):
  Sd.Word.pad(8n, 56n, b)

def U64.sext32(w: Word(32n)) -> Word(64n):
  Sd.Word.extend(32n, 32n, True{}, w)

def U64.sext8(b: Word(8n)) -> Word(64n):
  Sd.Word.extend(8n, 56n, True{}, b)

def U64.lo32(w: Word(64n)) -> Word(32n):
  Sd.Word.low(32n, 32n, w)

def U64.hi32(w: Word(64n)) -> Word(32n):
  Sd.Word.high(32n, 32n, w)

def U64.lo8(w: Word(64n)) -> Word(8n):
  Sd.Word.low(8n, 56n, w)

def U64.zext32(w: Word(64n)) -> Word(64n):
  Sd.Word.pad(32n, 32n, U64.lo32(w))

def U64.of_bytes4(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) -> Word(32n):
  Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))

def U64.w32_of_u32(+x: U32) -> Word(32n):
  U64.of_bytes4(Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)),
    Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n)))

def U64.of_u32(x: U32) -> Word(64n):
  Sd.Word.pad(32n, 32n, U64.w32_of_u32(x))

def U64.of_bytes8(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n), b4: Word(8n), b5: Word(8n), b6: Word(8n), b7: Word(8n)) -> Word(64n):
  Sd.Word.cat(32n, 32n, U64.of_bytes4(b0, b1, b2, b3), U64.of_bytes4(b4, b5, b6, b7))

def U64.to_bytes2(p: Word(8n) & Word(8n)) -> List<&2, Word(8n)>:
  (b2, b3) = p
  [b2, b3]

def U64.to_bytes3(p: Word(8n) & Word(16n)) -> List<&2, Word(8n)>:
  (b1, r2) = p
  Con{b1, U64.to_bytes2(Sd.Word.split(8n, 8n, r2))}

def U64.to_bytes4.of(p: Word(8n) & Word(24n)) -> List<&2, Word(8n)>:
  (b0, r1) = p
  Con{b0, U64.to_bytes3(Sd.Word.split(8n, 16n, r1))}

def U64.to_bytes4(w: Word(32n)) -> List<&2, Word(8n)>:
  U64.to_bytes4.of(Sd.Word.split(8n, 24n, w))

def U64.to_bytes8.of(p: Word(32n) & Word(32n)) -> List<&2, Word(8n)>:
  (lo, hi) = p
  List.append(&2, Word(8n), U64.to_bytes4(lo), U64.to_bytes4(hi))

def U64.to_bytes8(w: Word(64n)) -> List<&2, Word(8n)>:
  U64.to_bytes8.of(Sd.Word.split(32n, 32n, w))

# Comparisons & arithmetic
# ------------------------

def Bit.eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def U64.eq(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_eq(Word.cmp(64n, a, b))

def U64.lt_u(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_lt(Word.cmp(64n, a, b))

def U64.le_u(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_le(Word.cmp(64n, a, b))

def U64.gt_u(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_gt(Word.cmp(64n, a, b))

def U64.ge_u(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_ge(Word.cmp(64n, a, b))

def U64.neg(w: Word(64n)) -> Word(64n):
  Word.sub(64n, Word.zero(64n), w)

def U64.abs.if(neg: Bool, w: Word(64n)) -> Word(64n):
  match neg:
    case True{}:
      U64.neg(w)
    case False{}:
      w

def U64.abs(+w: Word(64n)) -> Word(64n):
  U64.abs.if(Sd.Word.msb(64n, w), w)

def U64.shl6(a: Word(64n), b: Word(64n)) -> Word(64n):
  Sd.Word.shl_by(64n, Word.to_nat(6n, Sd.Word.low(6n, 58n, b)), a)

def U64.shr6(a: Word(64n), b: Word(64n)) -> Word(64n):
  Sd.Word.shr_by(64n, Word.to_nat(6n, Sd.Word.low(6n, 58n, b)), a)

def U64.sar.step(n: Nat, s: Bool, w: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{_, t}:
          Sd.Word.push(p, s, t)

def U64.sar.go(k: Nat, +s: Bool, w: Word(64n)) -> Word(64n):
  match k:
    case 0n:
      w
    case 1n+p:
      U64.sar.go(p, s, U64.sar.step(64n, s, w))

def U64.sar6(+a: Word(64n), b: Word(64n)) -> Word(64n):
  U64.sar.go(Word.to_nat(6n, Sd.Word.low(6n, 58n, b)), Sd.Word.msb(64n, a), a)

def U64.shl5(a: Word(64n), b: Word(64n)) -> Word(64n):
  Sd.Word.pad(32n, 32n, Sd.Word.shl_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, b)), U64.lo32(a)))

def U64.shr5(a: Word(64n), b: Word(64n)) -> Word(64n):
  Sd.Word.pad(32n, 32n, Sd.Word.shr_by(32n, Word.to_nat(5n, Sd.Word.low(5n, 59n, b)), U64.lo32(a)))

def U64.sar32.go(k: Nat, +s: Bool, w: Word(32n)) -> Word(32n):
  match k:
    case 0n:
      w
    case 1n+p:
      U64.sar32.go(p, s, U64.sar.step(32n, s, w))

def U64.sar5(+a: Word(64n), b: Word(64n)) -> Word(64n):
  +lo = U64.lo32(a)
  Sd.Word.pad(32n, 32n, U64.sar32.go(Word.to_nat(5n, Sd.Word.low(5n, 59n, b)), Sd.Word.msb(32n, lo), lo))

# 128-bit by 64-bit unsigned division (rdx:rax / d -> (quot, rem)), returning None on #DE
def U64.div128.check(ok: Bool, q: Word(64n), r: Word(64n)) -> Maybe<&2, DivRes>:
  match ok:
    case True{}:
      Some{DivRes{q, r}}
    case False{}:
      None{}

def U64.div128.split(p: Word(64n) & Word(64n), r: Word(64n)) -> Maybe<&2, DivRes>:
  (qlo, qhi) = p
  U64.div128.check(Sd.Word.is_zero(64n, qhi), qlo, r)

def U64.div128.qr(qr: Word(128n) & Word(64n)) -> Maybe<&2, DivRes>:
  (q128, r) = qr
  U64.div128.split(Sd.Word.split(64n, 64n, q128), r)

def U64.div128.if(zero: Bool, hi: Word(64n), lo: Word(64n), d: Word(64n)) -> Maybe<&2, DivRes>:
  match zero:
    case True{}:
      None{}
    case False{}:
      U64.div128.qr(Sd.Word.divmod(64n, 128n, Sd.Word.cat(64n, 64n, lo, hi), d))

def U64.div_u128(hi: Word(64n), lo: Word(64n), +d: Word(64n)) -> Maybe<&2, DivRes>:
  U64.div128.if(Sd.Word.is_zero(64n, d), hi, lo, d)

# 128-bit by 64-bit signed division (rdx:rax / d -> (quot, rem)), matching x86 IDIV #DE rules
def U128.neg(w: Word(128n)) -> Word(128n):
  Word.sub(128n, Word.zero(128n), w)

def U128.abs.if(neg: Bool, w: Word(128n)) -> Word(128n):
  match neg:
    case True{}:
      U128.neg(w)
    case False{}:
      w

def U64.idiv.sign(neg: Bool, w: Word(64n)) -> Word(64n):
  match neg:
    case True{}:
      U64.neg(w)
    case False{}:
      w

def U64.idiv.check(ok: Bool, q: Word(64n), r: Word(64n)) -> Maybe<&2, DivRes>:
  match ok:
    case True{}:
      Some{DivRes{q, r}}
    case False{}:
      None{}

def U64.idiv.range(qneg: Bool, +qlo: Word(64n)) -> Bool:
  match qneg:
    case False{}:
      Bool.not(Sd.Word.msb(64n, qlo))
    case True{}:
      U64.le_u(qlo, Sd.Word.top(64n))

def U64.idiv128.split(nneg: Bool, +qneg: Bool, p: Word(64n) & Word(64n), r: Word(64n)) -> Maybe<&2, DivRes>:
  (+qlo, qhi) = p
  U64.idiv.check(Bool.and(Sd.Word.is_zero(64n, qhi), U64.idiv.range(qneg, qlo)),
    U64.idiv.sign(qneg, qlo), U64.idiv.sign(nneg, r))

def U64.idiv128.qr(nneg: Bool, qneg: Bool, qr: Word(128n) & Word(64n)) -> Maybe<&2, DivRes>:
  (q128, r) = qr
  U64.idiv128.split(nneg, qneg, Sd.Word.split(64n, 64n, q128), r)

def U64.idiv128.if(zero: Bool, +hi: Word(64n), lo: Word(64n), +d: Word(64n)) -> Maybe<&2, DivRes>:
  match zero:
    case True{}:
      None{}
    case False{}:
      +num = Sd.Word.cat(64n, 64n, lo, hi)
      +nneg = Sd.Word.msb(64n, hi)
      +dneg = Sd.Word.msb(64n, d)
      +qneg = Bool.xor(nneg, dneg)
      U64.idiv128.qr(nneg, qneg, Sd.Word.divmod(64n, 128n, U128.abs.if(nneg, num), U64.abs(d)))

def U64.div_s128(hi: Word(64n), lo: Word(64n), +d: Word(64n)) -> Maybe<&2, DivRes>:
  U64.idiv128.if(Sd.Word.is_zero(64n, d), hi, lo, d)

# RFLAGS computation (width-parameterized for 8/32/64-bit ops)
# ------------------------------------------------------------

def Flags.add(+n: Nat, +a: Word(n), +b: Word(n), +r: Word(n)) -> Flags:
  +sa = Sd.Word.msb(n, a)
  +sb = Sd.Word.msb(n, b)
  +sr = Sd.Word.msb(n, r)
  +cf = Cmp.is_lt(Word.cmp(n, r, a))
  Flags{Sd.Word.is_zero(n, r), sr, cf, Bool.and(Bit.eq(sa, sb), Bool.xor(sr, sa))}

def Flags.sub(+n: Nat, +a: Word(n), +b: Word(n), +r: Word(n)) -> Flags:
  +sa = Sd.Word.msb(n, a)
  +sb = Sd.Word.msb(n, b)
  +sr = Sd.Word.msb(n, r)
  +cf = Cmp.is_lt(Word.cmp(n, a, b))
  Flags{Sd.Word.is_zero(n, r), sr, cf, Bool.and(Bool.xor(sa, sb), Bool.xor(sr, sa))}

def Flags.logic(+n: Nat, +r: Word(n)) -> Flags:
  Flags{Sd.Word.is_zero(n, r), Sd.Word.msb(n, r), False{}, False{}}

# inc preserves CF (x86 ISA spec)
def Flags.inc.of(f: Flags, old_cf: Bool) -> Flags:
  match f:
    case Flags{zf, sf, _, of}:
      Flags{zf, sf, old_cf, of}

def Flags.inc(+n: Nat, +a: Word(n), +r: Word(n), old_cf: Bool) -> Flags:
  Flags.inc.of(Flags.add(n, a, Sd.Word.from_nat(n, 1n), r), old_cf)

def Cond.holds(cc: Cond, f: Flags) -> Bool:
  match cc f:
    case Cond.e{} Flags{zf, _, _, _}:
      zf
    case Cond.ne{} Flags{zf, _, _, _}:
      Bool.not(zf)
    case Cond.b{} Flags{_, _, cf, _}:
      cf
    case Cond.be{} Flags{zf, _, cf, _}:
      Bool.or(cf, zf)
    case Cond.a{} Flags{zf, _, cf, _}:
      Bool.and(Bool.not(cf), Bool.not(zf))
    case Cond.ae{} Flags{_, _, cf, _}:
      Bool.not(cf)
    case Cond.l{} Flags{_, sf, _, of}:
      Bool.xor(sf, of)
    case Cond.le{} Flags{zf, sf, _, of}:
      Bool.or(zf, Bool.xor(sf, of))
    case Cond.g{} Flags{zf, sf, _, of}:
      Bool.and(Bool.not(zf), Bit.eq(sf, of))
    case Cond.ge{} Flags{_, sf, _, of}:
      Bit.eq(sf, of)

# Bits stream helper for undefined/nondeterministic flags
def Bits.take(xs: List<&2, Bool>) -> Bool & List<&2, Bool>:
  match xs:
    case Nil{}:
      (False{}, Nil{})
    case Con{b, rest}:
      (b, rest)

def Bits.flags.b3(b0: Bool, b1: Bool, b2: Bool, p: Bool & List<&2, Bool>) -> Flags & List<&2, Bool>:
  (b3, x4) = p
  (Flags{b0, b1, b2, b3}, x4)

def Bits.flags.b2(b0: Bool, b1: Bool, p: Bool & List<&2, Bool>) -> Flags & List<&2, Bool>:
  (b2, x3) = p
  Bits.flags.b3(b0, b1, b2, Bits.take(x3))

def Bits.flags.b1(b0: Bool, p: Bool & List<&2, Bool>) -> Flags & List<&2, Bool>:
  (b1, x2) = p
  Bits.flags.b2(b0, b1, Bits.take(x2))

def Bits.flags.b0(p: Bool & List<&2, Bool>) -> Flags & List<&2, Bool>:
  (b0, x1) = p
  Bits.flags.b1(b0, Bits.take(x1))

def Bits.flags(xs: List<&2, Bool>) -> Flags & List<&2, Bool>:
  Bits.flags.b0(Bits.take(xs))

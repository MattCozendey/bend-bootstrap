# Facts about X86: 64-bit words, byte packing, comparisons, and flags
# ===================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../wasm/kit.bend as K
import ../wasm/word.bend as W
import ../wasm/num.bend as N
import ../wasm/numop.bend as Q
import ../wasm/pack.bend as Pk

def Bs() -> Data:
  List<&2, Word(8n)>

# Split / cat helpers
# -------------------

def lo.cat(+lo: Word(32n), +hi: Word(32n)) -> {XW.U64.lo32(W.cat(32n, 32n, lo, hi)) == lo : Word(32n)}:
  W.low.cat(32n, 32n, lo, hi)

def hi.cat(+lo: Word(32n), +hi: Word(32n)) -> {XW.U64.hi32(W.cat(32n, 32n, lo, hi)) == hi : Word(32n)}:
  W.high.cat(32n, 32n, lo, hi)

def cat.eta(+w: Word(64n)) -> {W.cat(32n, 32n, XW.U64.lo32(w), XW.U64.hi32(w)) == w : Word(64n)}:
  W.cat.eta(32n, 32n, w)

def cat.nil8(w: Word(8n)) -> {Sd.Word.cat(8n, 0n, w, WNil{}) == w : Word(8n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      {==}

def split.cat(+n: Nat, -m: Nat, +a: Word(n), +b: Word(m)) -> {Sd.Word.split(n, m, W.cat(n, m, a, b)) == (a, b) : Word(n) & Word(m)}:
  %Equal.sym(Word(n), Sd.Word.low(n, m, W.cat(n, m, a, b)), a, W.low.cat(n, m, a, b)) : {(_, Sd.Word.high(n, m, W.cat(n, m, a, b))) == (a, b) : Word(n) & Word(m)}
  %Equal.sym(Word(m), Sd.Word.high(n, m, W.cat(n, m, a, b)), b, W.high.cat(n, m, a, b)) : {(a, _) == (a, b) : Word(n) & Word(m)}
  {==}

# Byte serialization round-trips
# ------------------------------

def to_bytes4.of(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {XW.U64.to_bytes4(XW.U64.of_bytes4(b0, b1, b2, b3)) == [b0, b1, b2, b3] : Bs()}:
  +r2 = W.cat(8n, 8n, b2, b3)
  +r1 = W.cat(8n, 16n, b1, r2)
  %Equal.sym(Word(8n) & Word(24n), Sd.Word.split(8n, 24n, W.cat(8n, 24n, b0, r1)), (b0, r1), split.cat(8n, 24n, b0, r1)) :
    {XW.U64.to_bytes4.of(_) == [b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n) & Word(16n), Sd.Word.split(8n, 16n, r1), (b1, r2), split.cat(8n, 16n, b1, r2)) :
    {Con{b0, XW.U64.to_bytes3(_)} == [b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n) & Word(8n), Sd.Word.split(8n, 8n, r2), (b2, b3), split.cat(8n, 8n, b2, b3)) :
    {Con{b0, Con{b1, XW.U64.to_bytes2(_)}} == [b0, b1, b2, b3] : Bs()}
  {==}

def to_bytes8.of(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n)) ->
  {XW.U64.to_bytes8(XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}:
  +lo = XW.U64.of_bytes4(b0, b1, b2, b3)
  +hi = XW.U64.of_bytes4(b4, b5, b6, b7)
  %Equal.sym(Word(32n) & Word(32n), Sd.Word.split(32n, 32n, W.cat(32n, 32n, lo, hi)), (lo, hi), split.cat(32n, 32n, lo, hi)) :
    {XW.U64.to_bytes8.of(_) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes4(lo), [b0, b1, b2, b3], to_bytes4.of(b0, b1, b2, b3)) :
    {List.append(&2, Word(8n), _, XW.U64.to_bytes4(hi)) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes4(hi), [b4, b5, b6, b7], to_bytes4.of(b4, b5, b6, b7)) :
    {List.append(&2, Word(8n), [b0, b1, b2, b3], _) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  {==}

def u32.bits(u: U32) -> Word(32n):
  match u:
    case U32{v}:
      v

def pk.of.eq(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Pk.Of(b0, b1, b2, b3) == U32{XW.U64.of_bytes4(b0, b1, b2, b3)} : U32}:
  Equal.cong(Word(8n), U32, x => U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, x)))},
    Sd.Word.cat(8n, 0n, b3, WNil{}), b3, cat.nil8(b3))

def w32.eta(+w: Word(32n)) ->
  {XW.U64.of_bytes4(Sd.Word.low(8n, 24n, w), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
    Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w)) == w : Word(32n)}:
  +b0 = Sd.Word.low(8n, 24n, w)
  +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w))
  +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w))
  +b3 = Sd.Word.high(24n, 8n, w)
  +u = {U32{w} : U32}
  +e = Equal.trans(U32, U32{XW.U64.of_bytes4(b0, b1, b2, b3)}, Pk.Of(b0, b1, b2, b3), u,
    Equal.sym(U32, Pk.Of(b0, b1, b2, b3), U32{XW.U64.of_bytes4(b0, b1, b2, b3)}, pk.of.eq(b0, b1, b2, b3)), Pk.cut(u))
  Equal.cong(U32, Word(32n), x => u32.bits(x), U32{XW.U64.of_bytes4(b0, b1, b2, b3)}, u, e)

def of_bytes4.u32(+u: U32) -> {U32{XW.U64.w32_of_u32(u)} == u : U32}:
  match u:
    case U32{+w}:
      +b0 = Sd.Word.low(8n, 24n, w)
      +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w))
      +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w))
      +b3 = Sd.Word.high(24n, 8n, w)
      +u0 = {U32{w} : U32}
      +e0 = Pk.at0(u0)
      +e1 = Pk.at8(u0)
      +e2 = Pk.at16(u0)
      +e3 = {Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(u0, 24n)), Sd.Byte.from_u32(Pk.Of(b3, Pk.Z(), Pk.Z(), Pk.Z())), b3,
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(x), U32.shrn(u0, 24n), Pk.Of(b3, Pk.Z(), Pk.Z(), Pk.Z()),
          (%Pk.cut(u0) : {U32.shrn(_, 24n) == Pk.Of(b3, Pk.Z(), Pk.Z(), Pk.Z()) : U32}; Pk.down24(b0, b1, b2, b3))),
        Pk.byte.of(b3, Pk.Z(), Pk.Z(), Pk.Z())) : {Sd.Byte.from_u32(U32.shrn(u0, 24n)) == b3 : Word(8n)}}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(u0), b0, e0) : {U32{XW.U64.of_bytes4(_, Sd.Byte.from_u32(U32.shrn(u0, 8n)), Sd.Byte.from_u32(U32.shrn(u0, 16n)), Sd.Byte.from_u32(U32.shrn(u0, 24n)))} == u0 : U32}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(u0, 8n)), b1, e1) : {U32{XW.U64.of_bytes4(b0, _, Sd.Byte.from_u32(U32.shrn(u0, 16n)), Sd.Byte.from_u32(U32.shrn(u0, 24n)))} == u0 : U32}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(u0, 16n)), b2, e2) : {U32{XW.U64.of_bytes4(b0, b1, _, Sd.Byte.from_u32(U32.shrn(u0, 24n)))} == u0 : U32}
      %Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(u0, 24n)), b3, e3) : {U32{XW.U64.of_bytes4(b0, b1, b2, _)} == u0 : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, XW.U64.of_bytes4(b0, b1, b2, b3), w, w32.eta(w))

def w32_of_u32.bits(+w: Word(32n)) -> {XW.U64.w32_of_u32(U32{w}) == w : Word(32n)}:
  Equal.cong(U32, Word(32n), x => u32.bits(x), U32{XW.U64.w32_of_u32(U32{w})}, U32{w}, of_bytes4.u32(U32{w}))

def to_bytes4.u32(+w: Word(32n)) -> {XW.U64.to_bytes4(w) == Pk.Four(U32{w}, Nil{}) : Bs()}:
  +b0 = Sd.Word.low(8n, 24n, w)
  +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w))
  +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w))
  +b3 = Sd.Word.high(24n, 8n, w)
  %w32.eta(w) : {XW.U64.to_bytes4(_) == Pk.Four(U32{_}, Nil{}) : Bs()}
  %pk.of.eq(b0, b1, b2, b3) : {XW.U64.to_bytes4(XW.U64.of_bytes4(b0, b1, b2, b3)) == Pk.Four(_, Nil{}) : Bs()}
  Equal.trans(Bs(), XW.U64.to_bytes4(XW.U64.of_bytes4(b0, b1, b2, b3)), [b0, b1, b2, b3], Pk.Four(Pk.Of(b0, b1, b2, b3), Nil{}),
    to_bytes4.of(b0, b1, b2, b3), Equal.sym(Bs(), Pk.Four(Pk.Of(b0, b1, b2, b3), Nil{}), [b0, b1, b2, b3], Pk.four.of(b0, b1, b2, b3, Nil{})))

def to_bytes8.len(+w: Word(64n)) -> {List.length(&2, Word(8n), XW.U64.to_bytes8(w)) == 8n : Nat}:
  +lo = XW.U64.lo32(w)
  +hi = XW.U64.hi32(w)
  %cat.eta(w) : {List.length(&2, Word(8n), XW.U64.to_bytes8(_)) == 8n : Nat}
  %Equal.sym(Word(32n) & Word(32n), Sd.Word.split(32n, 32n, W.cat(32n, 32n, lo, hi)), (lo, hi), split.cat(32n, 32n, lo, hi)) :
    {List.length(&2, Word(8n), XW.U64.to_bytes8.of(_)) == 8n : Nat}
  %Equal.sym(Bs(), XW.U64.to_bytes4(lo), Pk.Four(U32{lo}, Nil{}), to_bytes4.u32(lo)) :
    {List.length(&2, Word(8n), List.append(&2, Word(8n), _, XW.U64.to_bytes4(hi))) == 8n : Nat}
  %Equal.sym(Bs(), XW.U64.to_bytes4(hi), Pk.Four(U32{hi}, Nil{}), to_bytes4.u32(hi)) :
    {List.length(&2, Word(8n), List.append(&2, Word(8n), Pk.Four(U32{lo}, Nil{}), _)) == 8n : Nat}
  {==}

def to_bytes4.len(+w: Word(32n)) -> {List.length(&2, Word(8n), XW.U64.to_bytes4(w)) == 4n : Nat}:
  %Equal.sym(Bs(), XW.U64.to_bytes4(w), Pk.Four(U32{w}, Nil{}), to_bytes4.u32(w)) : {List.length(&2, Word(8n), _) == 4n : Nat}
  {==}

# Word equality and comparison
# ----------------------------

def cmp.refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, cmp.refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, cmp.refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def cmp.fin.same(b: Bool, c: Cmp, h: {Word.cmp.fin(b, b, c) == EQ{} : Cmp}) -> {c == EQ{} : Cmp}:
  match b c:
    case False{} LT{}:
      K.ff({LT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), LT{}, EQ{}, h))
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      K.ff({GT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), GT{}, EQ{}, h))
    case True{} LT{}:
      K.ff({LT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), LT{}, EQ{}, h))
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      K.ff({GT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), GT{}, EQ{}, h))

def cmp.fin.diff(-A: Type, a: Bool, b: Bool, c: Cmp, d: {Bool.xor(a, b) == True{} : Bool}, h: {Word.cmp.fin(a, b, c) == EQ{} : Cmp}) -> A:
  match a b c:
    case False{} True{} LT{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), LT{}, EQ{}, h))
    case False{} True{} EQ{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), LT{}, EQ{}, h))
    case False{} True{} GT{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), GT{}, EQ{}, h))
    case True{} False{} LT{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), LT{}, EQ{}, h))
    case True{} False{} EQ{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), GT{}, EQ{}, h))
    case True{} False{} GT{}:
      K.ff(A, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), GT{}, EQ{}, h))
    case False{} False{} _:
      K.ff(A, d)
    case True{} True{} _:
      K.ff(A, d)

def cmp.eq(n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}:
      W.con.eq(p, False{}, t, u, cmp.eq(p, t, u, cmp.fin.same(False{}, Word.cmp(p, t, u), h)))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      W.con.eq(p, True{}, t, u, cmp.eq(p, t, u, cmp.fin.same(True{}, Word.cmp(p, t, u), h)))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      cmp.fin.diff({WCon{False{}, t} == WCon{True{}, u} : Word(1n+p)}, False{}, True{}, Word.cmp(p, t, u), {==}, h)
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      cmp.fin.diff({WCon{True{}, t} == WCon{False{}, u} : Word(1n+p)}, True{}, False{}, Word.cmp(p, t, u), {==}, h)

def is_eq.cmp(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def u64.eq.refl(+a: Word(64n)) -> {XW.U64.eq(a, a) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, a), EQ{}, cmp.refl(64n, a)) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def u64.eq.sound(+a: Word(64n), +b: Word(64n), h: {XW.U64.eq(a, b) == True{} : Bool}) -> {a == b : Word(64n)}:
  cmp.eq(64n, a, b, is_eq.cmp(Word.cmp(64n, a, b), h))

def u64.ne.of_hi(+a: Word(64n), +b: Word(64n), h: {XW.U64.hi32(a) != XW.U64.hi32(b) : Word(32n)}) -> {a != b : Word(64n)}:
  e => h(Equal.cong(Word(64n), Word(32n), x => XW.U64.hi32(x), a, b, e))

def u64.lt.nat(+a: Word(64n), +b: Word(64n)) -> {XW.U64.lt_u(a, b) == Nat.is_lt(Word.to_nat(64n, a), Word.to_nat(64n, b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(64n, a, b), Nat.cmp(Word.to_nat(64n, a), Word.to_nat(64n, b)), Q.cmp.to(64n, a, b))

def u64.le.nat(+a: Word(64n), +b: Word(64n)) -> {XW.U64.le_u(a, b) == Nat.is_le(Word.to_nat(64n, a), Word.to_nat(64n, b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(64n, a, b), Nat.cmp(Word.to_nat(64n, a), Word.to_nat(64n, b)), Q.cmp.to(64n, a, b))

def u64.ge.nat(+a: Word(64n), +b: Word(64n)) -> {XW.U64.ge_u(a, b) == Nat.is_ge(Word.to_nat(64n, a), Word.to_nat(64n, b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, a, b), Nat.cmp(Word.to_nat(64n, a), Word.to_nat(64n, b)), Q.cmp.to(64n, a, b))

def u64.gt.nat(+a: Word(64n), +b: Word(64n)) -> {XW.U64.gt_u(a, b) == Nat.is_gt(Word.to_nat(64n, a), Word.to_nat(64n, b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), Word.cmp(64n, a, b), Nat.cmp(Word.to_nat(64n, a), Word.to_nat(64n, b)), Q.cmp.to(64n, a, b))

# Hi32-preserving 64-bit addition
# -------------------------------

def adc.zero(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, adc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, adc.zero(p, t))

def add.cat.no_carry(+a: Word(32n), +b: Word(32n), +hi: Word(32n), h: {W.out(32n, a, b, False{}, False{}) == False{} : Bool}) ->
  {Word.add(64n, W.cat(32n, 32n, a, hi), W.cat(32n, 32n, b, Word.zero(32n))) == W.cat(32n, 32n, Word.add(32n, a, b), hi) : Word(64n)}:
  +e1 = W.adc.cat(32n, 32n, a, b, hi, Word.zero(32n), False{}, False{})
  %Equal.sym(Word(64n), Word.adc(64n, W.cat(32n, 32n, a, hi), W.cat(32n, 32n, b, Word.zero(32n)), False{}, False{}),
    W.cat(32n, 32n, Word.adc(32n, a, b, False{}, False{}), Word.adc(32n, hi, Word.zero(32n), False{}, W.out(32n, a, b, False{}, False{}))), e1) :
    {_ == W.cat(32n, 32n, Word.add(32n, a, b), hi) : Word(64n)}
  %Equal.sym(Bool, W.out(32n, a, b, False{}, False{}), False{}, h) :
    {W.cat(32n, 32n, Word.add(32n, a, b), Word.adc(32n, hi, Word.zero(32n), False{}, _)) == W.cat(32n, 32n, Word.add(32n, a, b), hi) : Word(64n)}
  Equal.cong(Word(32n), Word(64n), x => W.cat(32n, 32n, Word.add(32n, a, b), x), Word.adc(32n, hi, Word.zero(32n), False{}, False{}), hi, adc.zero(32n, hi))

# Flags and condition codes
# -------------------------

def cond.e.sub(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(n, a, b, Word.sub(n, a, b))) == Sd.Word.is_zero(n, Word.sub(n, a, b)) : Bool}:
  {==}

def cond.b.sub(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(n, a, b, Word.sub(n, a, b))) == Cmp.is_lt(Word.cmp(n, a, b)) : Bool}:
  {==}

def cond.ae.sub(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(n, a, b, Word.sub(n, a, b))) == Bool.not(Cmp.is_lt(Word.cmp(n, a, b))) : Bool}:
  {==}

def not.lt.is_ge(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def and.self(n: Nat, a: Word(n)) -> {Word.and(n, a, a) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.and(p, t, t), t, and.self(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.and(p, t, t), t, and.self(p, t))

def cond.e.test(+n: Nat, +a: Word(n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.logic(n, Word.and(n, a, a))) == Sd.Word.is_zero(n, a) : Bool}:
  Equal.cong(Word(n), Bool, w => Sd.Word.is_zero(n, w), Word.and(n, a, a), a, and.self(n, a))

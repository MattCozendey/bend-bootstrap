import Base
import ../../../Compiler/shared/wasm/kit.bend as K
import ./subst_bits.bend as Bi

# The bits of or, and, a shift and 0
# ==================================

def bit_or(n: Nat, a: Word(n), b: Word(n), i: Nat) -> {Bi.Bit(n, Word.or(n, a, b), i) == Bool.or(Bi.Bit(n, a, i), Bi.Bit(n, b, i)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{x, s} WCon{y, t}:
          match i:
            case 0n:
              {==}
            case 1n+k:
              bit_or(p, s, t, k)

def bit_and(n: Nat, a: Word(n), b: Word(n), i: Nat) -> {Bi.Bit(n, Word.and(n, a, b), i) == Bool.and(Bi.Bit(n, a, i), Bi.Bit(n, b, i)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{x, s} WCon{y, t}:
          match i:
            case 0n:
              {==}
            case 1n+k:
              bit_and(p, s, t, k)

def bit_pad(p: Nat, t: Word(p), i: Nat) -> {Bi.Bit(1n+p, Word.shr.pad(p, t), i) == Bi.Bit(p, t, i) : Bool}:
  match p:
    case 0n:
      match i:
        case 0n:
          {==}
        case 1n+k:
          {==}
    case 1n+q:
      match t:
        case WCon{b, u}:
          match i:
            case 0n:
              {==}
            case 1n+k:
              bit_pad(q, u, k)

def bit_shr(n: Nat, w: Word(n), i: Nat) -> {Bi.Bit(n, Word.shr(n, w), i) == Bi.Bit(n, w, 1n+i) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          bit_pad(p, t, i)

def fin_b(b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(b, False{}, c)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b c:
    case False{} _:
      {==}
    case True{} LT{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} GT{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} EQ{}:
      K.ff({True{} == False{} : Bool}, h)

def fin_c(b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(b, False{}, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case GT{}:
      h
    case EQ{}:
      {==}

def bit_zero(n: Nat, w: Word(n), i: Nat, h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) -> {Bi.Bit(n, w, i) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          match i:
            case 0n:
              fin_b(b, Word.cmp(p, t, Word.zero(p)), h)
            case 1n+k:
              bit_zero(p, t, k, fin_c(b, Word.cmp(p, t, Word.zero(p)), h))

# The same, in a U32
# ------------------

def ubit_or(x: U32, y: U32, i: Nat) -> {Bi.UBit(U32.or(x, y), i) == Bool.or(Bi.UBit(x, i), Bi.UBit(y, i)) : Bool}:
  match x y:
    case U32{a} U32{b}:
      bit_or(32n, a, b, i)

def ubit_and(x: U32, y: U32, i: Nat) -> {Bi.UBit(U32.and(x, y), i) == Bool.and(Bi.UBit(x, i), Bi.UBit(y, i)) : Bool}:
  match x y:
    case U32{a} U32{b}:
      bit_and(32n, a, b, i)

def ubit_shr(x: U32, i: Nat) -> {Bi.UBit(U32.shr(x), i) == Bi.UBit(x, 1n+i) : Bool}:
  match x:
    case U32{w}:
      bit_shr(32n, w, i)

def ubit_zero(x: U32, i: Nat, h: {U32.is_zero(x) == True{} : Bool}) -> {Bi.UBit(x, i) == False{} : Bool}:
  match x:
    case U32{w}:
      bit_zero(32n, w, i, h)

# Bools
# -----

def or_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.ft({b == False{} : Bool}, h)

def and_t(a: Bool, c: Bool, m: {c == True{} : Bool}, h: {Bool.and(a, c) == False{} : Bool}) -> {a == False{} : Bool}:
  match a c:
    case False{} _:
      {==}
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, m)

# a part of an or has no bit where the or has none
def or_bit_l(+x: U32, +y: U32, +i: Nat, h: {Bi.UBit(U32.or(x, y), i) == False{} : Bool}) -> {Bi.UBit(x, i) == False{} : Bool}:
  or_l(Bi.UBit(x, i), Bi.UBit(y, i), Equal.trans(Bool, Bool.or(Bi.UBit(x, i), Bi.UBit(y, i)), Bi.UBit(U32.or(x, y), i), False{}, Equal.sym(Bool, Bi.UBit(U32.or(x, y), i), Bool.or(Bi.UBit(x, i), Bi.UBit(y, i)), ubit_or(x, y, i)), h))

def or_bit_r(+x: U32, +y: U32, +i: Nat, h: {Bi.UBit(U32.or(x, y), i) == False{} : Bool}) -> {Bi.UBit(y, i) == False{} : Bool}:
  or_r(Bi.UBit(x, i), Bi.UBit(y, i), Equal.trans(Bool, Bool.or(Bi.UBit(x, i), Bi.UBit(y, i)), Bi.UBit(U32.or(x, y), i), False{}, Equal.sym(Bool, Bi.UBit(U32.or(x, y), i), Bool.or(Bi.UBit(x, i), Bi.UBit(y, i)), ubit_or(x, y, i)), h))

# a clear bit under a mask m that has the bit
def clear_at(+x: U32, +m: U32, +i: Nat, hm: {Bi.UBit(m, i) == True{} : Bool}, h: {U32.is_zero(U32.and(x, m)) == True{} : Bool}) -> {Bi.UBit(x, i) == False{} : Bool}:
  and_t(Bi.UBit(x, i), Bi.UBit(m, i), hm, Equal.trans(Bool, Bool.and(Bi.UBit(x, i), Bi.UBit(m, i)), Bi.UBit(U32.and(x, m), i), False{}, Equal.sym(Bool, Bi.UBit(U32.and(x, m), i), Bool.and(Bi.UBit(x, i), Bi.UBit(m, i)), ubit_and(x, m, i)), ubit_zero(U32.and(x, m), i, h)))

# the bits that bit 31 fills: one of them, where it is set, says that x has bit 31
def fill(x: U32, i: Nat, F: U32, c: Bool, e: {U32.is_zero(U32.and(x, 2147483648)) == c : Bool}, hF: {Bi.UBit(F, i) == True{} : Bool}, h: {Bi.UBit(Bool.pick(U32, c, 0, F), i) == False{} : Bool}) -> {Bi.UBit(x, 31n) == False{} : Bool}:
  match c:
    case True{}:
      clear_at(x, 2147483648, 31n, {==}, e)
    case False{}:
      K.ff({Bi.UBit(x, 31n) == False{} : Bool}, Equal.trans(Bool, False{}, Bi.UBit(F, i), True{}, Equal.sym(Bool, Bi.UBit(F, i), False{}, h), hF))

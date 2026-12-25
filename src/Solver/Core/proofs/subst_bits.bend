import Base
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../store.bend as S
import ./meaning.bend as Mg
import ./subst_terms.bend as Tm

# The bits of a number and of a row
# =================================

def and_bools(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and_words(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match a b c:
        case WCon{+x, +a} WCon{+y, +b} WCon{+z, +c}:
          %and_words(p, a, b, c) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, a, b), c)} == WCon{Bool.and(x, Bool.and(y, z)), _} : Word(1n+p)}
          %and_bools(x, y, z) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, a, b), c)} == WCon{_, Word.and(p, Word.and(p, a, b), c)} : Word(1n+p)}
          {==}

def and_and(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, x, y), z), Word.and(32n, x, Word.and(32n, y, z)), and_words(32n, x, y, z))

def keep_quan(m: U32) -> {S.Mask.keep(S.Quan.of(m)) == S.Quan.of(m) : U32}:
  and_and(m, 3, 67108867)

def quan_quan(m: U32) -> {S.Quan.of(S.Quan.of(m)) == S.Quan.of(m) : U32}:
  and_and(m, 3, 3)

def keep_keep(m: U32) -> {S.Mask.keep(S.Mask.keep(m)) == S.Mask.keep(m) : U32}:
  and_and(m, 67108867, 67108867)

def quan_keep(m: U32) -> {S.Quan.of(S.Mask.keep(m)) == S.Quan.of(m) : U32}:
  and_and(m, 67108867, 3)

def named_keep(+m: U32) -> {S.Mask.named(S.Mask.keep(m)) == S.Mask.named(m) : Bool}:
  Equal.cong(U32, Bool, x => Bool.not(U32.is_zero(x)), U32.and(S.Mask.keep(m), 67108864), U32.and(m, 67108864), and_and(m, 67108867, 67108864))

# Numbers
# -------

def u_of(x: U32) -> {U.U(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U.U(Word.to_nat(32n, w)), U32{N.from(32n, Word.to_nat(32n, w))}, U32{w}, N.u32.from(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, Word.to_nat(32n, w)), w, Q.inc.to(32n, w)))

def nat_u(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {U32.to_nat(U.U(n)) == n : Nat}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.to_nat(_) == n : Nat}
  A.u32.number(n, h)

# a kind as a number
def kind_u(+t: U32) -> {S.Ref.kind(t) == U.U(Mg.Knd(t)) : U32}:
  Equal.sym(U32, U.U(Mg.Knd(t)), S.Ref.kind(t), u_of(S.Ref.kind(t)))

def is_kind(+t: U32, -k: Nat, -j: U32, e: {Mg.Knd(t) == k : Nat}) -> {S.Ref.is(t, j) == U32.is_eq(U.U(k), j) : Bool}:
  %e : {S.Ref.is(t, j) == U32.is_eq(U.U(_), j) : Bool}
  Equal.cong(U32, Bool, x => U32.is_eq(x, j), S.Ref.kind(t), U.U(Mg.Knd(t)), kind_u(t))

def zero_u(+n: Nat, h: {N.fits(32n, 1n+n) == True{} : Bool}) -> {U32.is_zero(U.U(1n+n)) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(1n+n), U.U(0n)), GT{}, U.cmp(1n+n, 0n, h, {==}))

# The highest bit
# ---------------

# 2^n in 1 + n bits
def Top(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, Top(p)}

def top_lt.fin(c: Cmp, b: Bool) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match c b:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}

def top_zero.fin(c: Cmp, b: Bool) -> {Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c b:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}

def top_lt(n: Nat, a: Word(1n+n)) -> {Cmp.is_lt(Word.cmp(1n+n, a, Top(n))) == Cmp.is_eq(Word.cmp(1n+n, Word.and(1n+n, a, Top(n)), Word.zero(1n+n))) : Bool}:
  match n:
    case 0n:
      match a:
        case WCon{b, t}:
          match b:
            case True{}:
              {==}
            case False{}:
              {==}
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          +z = Word.cmp(1n+p, Word.and(1n+p, t, Top(p)), Word.zero(1n+p))
          +l = Word.cmp(1n+p, t, Top(p))
          %Equal.sym(Bool, Cmp.is_lt(Word.cmp.fin(b, False{}, l)), Cmp.is_lt(l), top_lt.fin(l, b)) : {_ == Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, z)) : Bool}
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, z)), Cmp.is_eq(z), top_zero.fin(z, b)) : {Cmp.is_lt(l) == _ : Bool}
          top_lt(p, t)

# below 2^31 or with bit 31
def old_lt(t: U32) -> {U32.is_lt(t, 2147483648) == Bool.not(Mg.Ref.is_new(t)) : Bool}:
  match t:
    case U32{+w}:
      %Equal.sym(Bool, Bool.not(Bool.not(U32.is_zero(U32.and(U32{w}, 2147483648)))), U32.is_zero(U32.and(U32{w}, 2147483648)), U.not.not(U32.is_zero(U32.and(U32{w}, 2147483648)))) : {U32.is_lt(U32{w}, 2147483648) == _ : Bool}
      top_lt(31n, w)

# A free variable has all its bits from its level
# -----------------------------------------------

# after n low bits
def High(n: Nat, a: Word(Nat.add(n, 8n))) -> Word(8n):
  match n:
    case 0n:
      a
    case 1n+p:
      match a:
        case WCon{_, t}:
          High(p, t)

# n bits b, and then the bits x
def Pad(n: Nat, +b: Bool, x: Word(8n)) -> Word(Nat.add(n, 8n)):
  match n:
    case 0n:
      x
    case 1n+p:
      WCon{b, Pad(p, b, x)}

def free_bit(b: Bool) -> {Bool.or(Bool.or(False{}, Bool.and(b, True{})), False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def free_high(a: Word(8n), h: {a == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}) -> {Word.or(8n, Word.or(8n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.and(8n, a, Word.zero(8n))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}) == a : Word(8n)}:
  %Equal.sym(Word(8n), a, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, h) : {Word.or(8n, Word.or(8n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.and(8n, _, Word.zero(8n))), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}) == _ : Word(8n)}
  {==}

def free_low(n: Nat, a: Word(Nat.add(n, 8n)), h: {High(n, a) == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}) -> {Word.or(Nat.add(n, 8n), Word.or(Nat.add(n, 8n), Pad(n, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}), Word.and(Nat.add(n, 8n), a, Pad(n, True{}, Word.zero(8n)))), Pad(n, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}})) == a : Word(Nat.add(n, 8n))}:
  match n:
    case 0n:
      free_high(a, h)
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          +r = Word.or(Nat.add(p, 8n), Word.or(Nat.add(p, 8n), Pad(p, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}), Word.and(Nat.add(p, 8n), t, Pad(p, True{}, Word.zero(8n)))), Pad(p, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}))
          %Equal.sym(Bool, Bool.or(Bool.or(False{}, Bool.and(b, True{})), False{}), b, free_bit(b)) : {WCon{_, r} == WCon{b, t} : Word(1n+Nat.add(p, 8n))}
          Equal.cong(Word(Nat.add(p, 8n)), Word(1n+Nat.add(p, 8n)), v => WCon{b, v}, r, t, free_low(p, t, h))

# the bit i
def Bit(n: Nat, w: Word(n), i: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          match i:
            case 0n:
              b
            case 1n+i:
              Bit(p, t, i)

def UBit(x: U32, i: Nat) -> Bool:
  match x:
    case U32{w}:
      Bit(32n, w, i)

def bit_is(-x: U32, -y: U32, i: Nat, e: {x == y : U32}) -> {UBit(x, i) == UBit(y, i) : Bool}:
  Equal.cong(U32, Bool, u => UBit(u, i), x, y, e)

def and_true(b: Bool, c: Bool, h: {Bool.and(b, True{}) == c : Bool}) -> {b == c : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      h

def eight(-b0: Bool, -b1: Bool, -b2: Bool, -b3: Bool, -b4: Bool, -b5: Bool, -b6: Bool, -b7: Bool, e0: {b0 == False{} : Bool}, e1: {b1 == False{} : Bool}, e2: {b2 == False{} : Bool}, e3: {b3 == False{} : Bool}, e4: {b4 == True{} : Bool}, e5: {b5 == False{} : Bool}, e6: {b6 == False{} : Bool}, e7: {b7 == True{} : Bool}) -> {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}:
  %Equal.sym(Bool, b0, False{}, e0) : {WCon{_, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b1, False{}, e1) : {WCon{False{}, WCon{_, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b2, False{}, e2) : {WCon{False{}, WCon{False{}, WCon{_, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b3, False{}, e3) : {WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b4, True{}, e4) : {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b5, False{}, e5) : {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{_, WCon{b6, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b6, False{}, e6) : {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{_, WCon{b7, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  %Equal.sym(Bool, b7, True{}, e7) : {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{_, WNil{}}}}}}}}} == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
  {==}

# the last bit
def Last(n: Nat, a: Word(1n+n)) -> Bool:
  match n:
    case 0n:
      match a:
        case WCon{b, _}:
          b
    case 1n+p:
      match a:
        case WCon{_, t}:
          Last(p, t)

def ULast(x: U32) -> Bool:
  match x:
    case U32{w}:
      Last(31n, w)

def last_is(n: Nat, a: Word(1n+n), h: {Cmp.is_eq(Word.cmp(1n+n, Word.and(1n+n, a, Top(n)), Word.zero(1n+n))) == False{} : Bool}) -> {Last(n, a) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WCon{b, t}:
          match b:
            case True{}:
              {==}
            case False{}:
              Equal.sym(Bool, True{}, False{}, h)
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          +z = Word.cmp(1n+p, Word.and(1n+p, t, Top(p)), Word.zero(1n+p))
          last_is(p, t, (%top_zero.fin(z, b) : {_ == False{} : Bool}; h))

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  K.not.t(b, h)

def free_bits(t: U32, +hk: {S.Ref.kind(t) == 16 : U32}, +hc: {U32.and(t, 1610612736) == 0 : U32}, +hn: {Mg.Ref.is_new(t) == True{} : Bool}) -> {S.Ref.free(S.Ref.at(t)) == t : U32}:
  match t:
    case U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.or(32n, Pad(24n, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}), Word.and(32n, WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Pad(24n, True{}, Word.zero(8n)))), Pad(24n, False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}})), WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
        free_low(24n, WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, eight(b0, b1, b2, b3, b4, b5, b6, b7,
          and_true(b0, False{}, bit_is(S.Ref.kind(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), 16, 0n, hk)),
          and_true(b1, False{}, bit_is(S.Ref.kind(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), 16, 1n, hk)),
          and_true(b2, False{}, bit_is(S.Ref.kind(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), 16, 2n, hk)),
          and_true(b3, False{}, bit_is(S.Ref.kind(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), 16, 3n, hk)),
          and_true(b4, True{}, bit_is(S.Ref.kind(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), 16, 4n, hk)),
          and_true(b5, False{}, bit_is(U32.and(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 1610612736), 0, 29n, hc)),
          and_true(b6, False{}, bit_is(U32.and(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 1610612736), 0, 30n, hc)),
          last_is(31n, WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, not_true(U32.is_zero(U32.and(U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 2147483648)), hn)))))

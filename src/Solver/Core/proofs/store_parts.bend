import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_grow.bend as Gr
import ./store_loose.bend as Lo
import ./store_mk.bend as Mk
import ./store_two.bend as Tw
import ./store_is.bend as Si

# A pair in parts
# ===============

# Bits
# ----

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

def quan_quan(m: U32) -> {S.Quan.of(S.Quan.of(m)) == S.Quan.of(m) : U32}:
  and_and(m, 3, 3)

# the quantity that a part has says the same as the mask
def quan_part(+mm: U32) -> {Mg.Quan.of(mm) == Mg.Quan.of(S.Quan.of(mm)) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(mm), S.Quan.of(S.Quan.of(mm)), Equal.sym(U32, S.Quan.of(S.Quan.of(mm)), S.Quan.of(mm), quan_quan(mm)))

# Numbers
# -------

def most_a(a: Nat, b: Nat) -> {Nat.is_le(a, Mg.Most(a, b)) == True{} : Bool}:
  match a b:
    case 0n b:
      K.le.of_zero(b)
    case 1n++a 0n:
      K.le.refl(1n+a)
    case 1n+a 1n+b:
      most_a(a, b)

def most_b(a: Nat, b: Nat) -> {Nat.is_le(b, Mg.Most(a, b)) == True{} : Bool}:
  match a b:
    case 0n +b:
      K.le.refl(b)
    case 1n++a 0n:
      K.le.of_zero(1n+a)
    case 1n+a 1n+b:
      most_b(a, b)

# one less than n is below z too
def less_lt(+n: U32, +z: U32, nz: {U32.is_zero(n) == False{} : Bool}, h: {U32.is_lt(n, z) == True{} : Bool}) -> {U32.is_lt(U32.sub(n, 1), z) == True{} : Bool}:
  +p = U32.to_nat(U32.sub(n, 1))
  %Equal.sym(Bool, U32.is_lt(U32.sub(n, 1), z), Nat.is_lt(p, U32.to_nat(z)), Lo.lt_nat(U32.sub(n, 1), z)) : {_ == True{} : Bool}
  K.lt.pred(p, U32.to_nat(z), (%Gr.pred(n, nz) : {Nat.is_lt(_, U32.to_nat(z)) == True{} : Bool}; Q.lt.nat(n, z, h)))

# The part b of a row
# -------------------

def not_or(p: Bool, q: Bool, h: {Bool.not(Bool.or(p, q)) == True{} : Bool}) -> {Bool.not(q) == True{} : Bool}:
  match p:
    case True{}:
      K.ff({Bool.not(q) == True{} : Bool}, h)
    case False{}:
      h

def not_or_l(p: Bool, q: Bool, h: {Bool.not(Bool.or(p, q)) == True{} : Bool}) -> {Bool.not(p) == True{} : Bool}:
  match p:
    case True{}:
      h
    case False{}:
      {==}

def older_go(k: Bool, +a: U32, +b: U32, +cc: U32, -z: Bool, h: {Bool.and(Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z) == True{} : Bool}) -> {Bool.or(k, Bool.not(Mg.Ref.is_new(b))) == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      not_or_l(Mg.Ref.is_new(b), Mg.Ref.is_new(cc),
        (%Tw.new_or(b, cc) : {Bool.not(_) == True{} : Bool};
         not_or(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, cc)), (%Tw.new_or(a, U32.or(b, cc)) : {Bool.not(_) == True{} : Bool}; K.and.l(Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc)))), z, h)))))

# no bit 31 in a row says that its part b has none
def older_b(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +a: U32, +b: U32, +cc: U32, -z: Bool, h: {Bool.and(Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z) == True{} : Bool}) -> St.Older(c, b):
  match kn:
    case Mk.Knows{+k, +e}:
      %e : {Bool.or(_, Bool.not(Mg.Ref.is_new(b))) == True{} : Bool}
      older_go(k, a, b, cc, z, (%Equal.sym(Bool, k, St.Ctx.checks(c), e) : {Bool.and(Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z) == True{} : Bool}; h))

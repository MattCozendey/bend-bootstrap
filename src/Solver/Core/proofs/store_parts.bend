import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nat.bend as Na
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_grow.bend as Gr
import ./store_mk.bend as Mk
import ./store_two.bend as Tw
import ../../../Shared/proofs/nums.bend as Nu

# A pair in parts
# ===============

# Bits
# ----

def and_words(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match a b c:
        case WCon{+x, +a} WCon{+y, +b} WCon{+z, +c}:
          %and_words(p, a, b, c) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, a, b), c)} == WCon{Bool.and(x, Bool.and(y, z)), _} : Word(1n+p)}
          %Bo.and.assoc(x, y, z) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, a, b), c)} == WCon{_, Word.and(p, Word.and(p, a, b), c)} : Word(1n+p)}
          {==}

def and_and(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), Word.and(Nu.n32(), x, y), z), Word.and(Nu.n32(), x, Word.and(Nu.n32(), y, z)), and_words(Nu.n32(), x, y, z))

def quan_quan(m: U32) -> {S.Quan.of(S.Quan.of(m)) == S.Quan.of(m) : U32}:
  and_and(m, 3, 3)

# the quantity that a part has says the same as the mask
def quan_part(+mm: U32) -> {Mg.Quan.of(mm) == Mg.Quan.of(S.Quan.of(mm)) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(mm), S.Quan.of(S.Quan.of(mm)), Equal.sym(U32, S.Quan.of(S.Quan.of(mm)), S.Quan.of(mm), quan_quan(mm)))

# Numbers
# -------

def most_a(a: Nat, b: Nat) -> Bo.True(Nat.is_le(a, Mg.Most(a, b))):
  match a b:
    case 0n b:
      K.le.of_zero(b)
    case 1n++a 0n:
      K.le.refl(1n+a)
    case 1n+a 1n+b:
      most_a(a, b)

def most_b(a: Nat, b: Nat) -> Bo.True(Nat.is_le(b, Mg.Most(a, b))):
  match a b:
    case 0n +b:
      K.le.refl(b)
    case 1n++a 0n:
      K.le.of_zero(1n+a)
    case 1n+a 1n+b:
      most_b(a, b)

# one less than n is below z too
def less_lt(+n: U32, +z: U32, nz: Bo.False(U32.is_zero(n)), h: Bo.True(U32.is_lt(n, z))) -> Bo.True(U32.is_lt(U32.sub(n, 1), z)):
  +p = U32.to_nat(U32.sub(n, 1))
  %Equal.sym(Bool, U32.is_lt(U32.sub(n, 1), z), Nat.is_lt(p, U32.to_nat(z)), Na.lt.to(U32.sub(n, 1), z)) : Bo.True(_)
  K.lt.pred(p, U32.to_nat(z), (%Gr.pred(n, nz) : Bo.True(Nat.is_lt(_, U32.to_nat(z))); Q.lt.nat(n, z, h)))

# The part b of a row
# -------------------

def not_or(p: Bool, q: Bool, h: Bo.True(Bool.not(Bool.or(p, q)))) -> Bo.True(Bool.not(q)):
  match p:
    case True{}:
      K.ff(Bo.True(Bool.not(q)), h)
    case False{}:
      h

def not_or_l(p: Bool, q: Bool, h: Bo.True(Bool.not(Bool.or(p, q)))) -> Bo.True(Bool.not(p)):
  match p:
    case True{}:
      h
    case False{}:
      {==}

def older_go(k: Bool, +a: U32, +b: U32, +cc: U32, -z: Bool, h: Bo.True(Bool.and(Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z))) -> Bo.True(Bool.or(k, Bool.not(Mg.Ref.is_new(b)))):
  match k:
    case True{}:
      {==}
    case False{}:
      not_or_l(Mg.Ref.is_new(b), Mg.Ref.is_new(cc),
        (%Tw.new_or(b, cc) : Bo.True(Bool.not(_));
         not_or(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, cc)), (%Tw.new_or(a, U32.or(b, cc)) : Bo.True(Bool.not(_)); K.and.l(Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc)))), z, h)))))

# no bit 31 in a row says that its part b has none
def older_b(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +a: U32, +b: U32, +cc: U32, -z: Bool, h: Bo.True(Bool.and(Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z))) -> St.Older(c, b):
  match kn:
    case Mk.Knows{+k, +e}:
      %e : Bo.True(Bool.or(_, Bool.not(Mg.Ref.is_new(b))))
      older_go(k, a, b, cc, z, (%Equal.sym(Bool, k, St.Ctx.checks(c), e) : Bo.True(Bool.and(Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), z)); h))

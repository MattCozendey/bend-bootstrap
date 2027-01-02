import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_grow.bend as Gr
import ./store_mk.bend as Mk
import ../../../Shared/proofs/split.bend as By
import ./rows_base.bend as Ro
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/logic.bend as Lo

# A pair in parts
# ===============

# Bits
# ----
def quan_quan(m: U32) -> {S.Quan.of(S.Quan.of(m)) == S.Quan.of(m) : U32}:
  Lo.u32.and.assoc(m, 3, 3)
# Numbers
# -------


# no bit 31 in a row says that its part b has none
def older_b(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +a: U32, +b: U32, +cc: U32, -z: Bool, h: K.Yes(Bool.and(Bool.or(St.Ctx.checks(c), Bool.not(Mg.is_new.of2(a, b, cc))), z))) -> St.Older(c, b):
  match kn:
    case Mk.Knows{+k, +e}:
      +t2 = Mg.is_new.of2(a, b, cc)
      -t1 = Mg.Ref.is_new(U32.or(b, cc))
      %e : K.Yes(Bool.or(_, Bool.not(Mg.Ref.is_new(b))))
      By.bool(k, k2 => @h4: K.Yes(Bool.and(Bool.or(k2, Bool.not(t2)), z)) -> K.Yes(Bool.or(k2, Bool.not(Mg.Ref.is_new(b)))), h4 => {==}, h4 => By.bool(Mg.Ref.is_new(b), p2 => @h3: K.Yes(Bool.not(Bool.or(p2, Mg.Ref.is_new(cc)))) -> K.Yes(Bool.not(p2)), h3 => h3, h3 => {==})((%Ro.new_or(b, cc) : K.Yes(Bool.not(_)); By.bool(Mg.Ref.is_new(a), p => @h2: K.Yes(Bool.not(Bool.or(p, t1))) -> K.Yes(Bool.not(t1)), h2 => K.ff(K.Yes(Bool.not(t1)), h2), h2 => h2)((%Ro.new_or(a, U32.or(b, cc)) : K.Yes(Bool.not(_)); K.and.l(Bool.not(t2), z, h4))))))((%Equal.sym(Bool, k, St.Ctx.checks(c), e) : K.Yes(Bool.and(Bool.or(_, Bool.not(t2)), z)); h))

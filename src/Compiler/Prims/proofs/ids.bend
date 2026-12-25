# Prims: the numbers of the primitives
# ====================================

import Base
import ../impl.bend as Pm

# the primitives, as Prim.id counts them
def all() -> List<&2, Pm.Prim>:
  [Pm.Prim.nat_add{}, Pm.Prim.nat_sub{}, Pm.Prim.nat_mul{}, Pm.Prim.nat_double{}, Pm.Prim.nat_cmp{}, Pm.Prim.nat_is_eq{},
    Pm.Prim.nat_is_ne{}, Pm.Prim.nat_is_lt{}, Pm.Prim.nat_is_le{}, Pm.Prim.nat_is_gt{}, Pm.Prim.nat_is_ge{}, Pm.Prim.nat_min{},
    Pm.Prim.nat_max{}, Pm.Prim.word_cmp{}, Pm.Prim.word_to_nat{}, Pm.Prim.u32_add{}, Pm.Prim.u32_sub{}, Pm.Prim.u32_mul{},
    Pm.Prim.u32_and{}, Pm.Prim.u32_or{}, Pm.Prim.u32_xor{}, Pm.Prim.u32_not{}, Pm.Prim.u32_inc{}, Pm.Prim.u32_shl{},
    Pm.Prim.u32_shr{}, Pm.Prim.u32_shln{}, Pm.Prim.u32_shrn{}, Pm.Prim.u32_cmp{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_is_ne{},
    Pm.Prim.u32_is_lt{}, Pm.Prim.u32_is_le{}, Pm.Prim.u32_is_gt{}, Pm.Prim.u32_is_ge{}, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_min{},
    Pm.Prim.u32_max{}, Pm.Prim.u32_to_nat{}, Pm.Prim.u32_from_nat{}, Pm.Prim.byte_is_eq{}, Pm.Prim.byte_from_u32{}, Pm.Prim.byte_to_u32{},
    Pm.Prim.bool_not{}, Pm.Prim.bool_and{}, Pm.Prim.bool_or{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_cmp{}, Pm.Prim.bool_full_add{},
    Pm.Prim.bool_pick{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.cmp_is_le{}, Pm.Prim.cmp_is_gt{}, Pm.Prim.cmp_is_ge{},
    Pm.Prim.word_zero{}, Pm.Prim.word_not{}, Pm.Prim.word_and{}, Pm.Prim.word_or{}, Pm.Prim.word_xor{}, Pm.Prim.word_shl_put{},
    Pm.Prim.word_shl{}, Pm.Prim.word_shr_pad{}, Pm.Prim.word_shr{}, Pm.Prim.word_cmp_fin{}, Pm.Prim.word_inc{}, Pm.Prim.word_adc{},
    Pm.Prim.word_add{}, Pm.Prim.word_sub{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_mul{}, Pm.Prim.word_low{}, Pm.Prim.word_pad{},
    Pm.Prim.u32_lit0{}, Pm.Prim.word_shl_out_con{}, Pm.Prim.word_shl_out{}, Pm.Prim.u32_divmod_go_fin{}, Pm.Prim.u32_divmod_go_shl{},
    Pm.Prim.u32_divmod_go_rec{}, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_div_fin{}, Pm.Prim.u32_div_if{}, Pm.Prim.u32_div{},
    Pm.Prim.u32_mod_fin{}, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_mod{}, Pm.Prim.nat_divmod_go{}, Pm.Prim.nat_divmod{},
    Pm.Prim.u32_lit1{}, Pm.Prim.u32_lit_5{}, Pm.Prim.u32_lit_3{}, Pm.Prim.u32_lit_f{}, Pm.Prim.u32_lit_01{}, Pm.Prim.bool_to_u32{}, Pm.Prim.u32_log2_go{}, Pm.Prim.u32_popcount{}, Pm.Prim.u32_ctz{}, Pm.Prim.u32_log2{}]

def nth(ps: List<&2, Pm.Prim>, n: Nat) -> Pm.Prim:
  match ps n:
    case Nil{} _:
      Pm.Prim.nat_add{}
    case Con{p, _} 0n:
      p
    case Con{_, rest} 1n+m:
      nth(rest, m)

def id.nth(p: Pm.Prim) -> {nth(all(), Pm.Prim.id(p)) == p : Pm.Prim}:
  match p:
    case Pm.Prim.nat_add{}:
      {==}
    case Pm.Prim.nat_sub{}:
      {==}
    case Pm.Prim.nat_mul{}:
      {==}
    case Pm.Prim.nat_double{}:
      {==}
    case Pm.Prim.nat_cmp{}:
      {==}
    case Pm.Prim.nat_is_eq{}:
      {==}
    case Pm.Prim.nat_is_ne{}:
      {==}
    case Pm.Prim.nat_is_lt{}:
      {==}
    case Pm.Prim.nat_is_le{}:
      {==}
    case Pm.Prim.nat_is_gt{}:
      {==}
    case Pm.Prim.nat_is_ge{}:
      {==}
    case Pm.Prim.nat_min{}:
      {==}
    case Pm.Prim.nat_max{}:
      {==}
    case Pm.Prim.word_cmp{}:
      {==}
    case Pm.Prim.word_to_nat{}:
      {==}
    case Pm.Prim.u32_add{}:
      {==}
    case Pm.Prim.u32_sub{}:
      {==}
    case Pm.Prim.u32_mul{}:
      {==}
    case Pm.Prim.u32_and{}:
      {==}
    case Pm.Prim.u32_or{}:
      {==}
    case Pm.Prim.u32_xor{}:
      {==}
    case Pm.Prim.u32_not{}:
      {==}
    case Pm.Prim.u32_inc{}:
      {==}
    case Pm.Prim.u32_shl{}:
      {==}
    case Pm.Prim.u32_shr{}:
      {==}
    case Pm.Prim.u32_shln{}:
      {==}
    case Pm.Prim.u32_shrn{}:
      {==}
    case Pm.Prim.u32_cmp{}:
      {==}
    case Pm.Prim.u32_is_eq{}:
      {==}
    case Pm.Prim.u32_is_ne{}:
      {==}
    case Pm.Prim.u32_is_lt{}:
      {==}
    case Pm.Prim.u32_is_le{}:
      {==}
    case Pm.Prim.u32_is_gt{}:
      {==}
    case Pm.Prim.u32_is_ge{}:
      {==}
    case Pm.Prim.u32_is_zero{}:
      {==}
    case Pm.Prim.u32_min{}:
      {==}
    case Pm.Prim.u32_max{}:
      {==}
    case Pm.Prim.u32_to_nat{}:
      {==}
    case Pm.Prim.u32_from_nat{}:
      {==}
    case Pm.Prim.byte_is_eq{}:
      {==}
    case Pm.Prim.byte_from_u32{}:
      {==}
    case Pm.Prim.byte_to_u32{}:
      {==}
    case Pm.Prim.bool_not{}:
      {==}
    case Pm.Prim.bool_and{}:
      {==}
    case Pm.Prim.bool_or{}:
      {==}
    case Pm.Prim.bool_xor{}:
      {==}
    case Pm.Prim.bool_cmp{}:
      {==}
    case Pm.Prim.bool_full_add{}:
      {==}
    case Pm.Prim.bool_pick{}:
      {==}
    case Pm.Prim.cmp_is_eq{}:
      {==}
    case Pm.Prim.cmp_is_lt{}:
      {==}
    case Pm.Prim.cmp_is_le{}:
      {==}
    case Pm.Prim.cmp_is_gt{}:
      {==}
    case Pm.Prim.cmp_is_ge{}:
      {==}
    case Pm.Prim.word_zero{}:
      {==}
    case Pm.Prim.word_not{}:
      {==}
    case Pm.Prim.word_and{}:
      {==}
    case Pm.Prim.word_or{}:
      {==}
    case Pm.Prim.word_xor{}:
      {==}
    case Pm.Prim.word_shl_put{}:
      {==}
    case Pm.Prim.word_shl{}:
      {==}
    case Pm.Prim.word_shr_pad{}:
      {==}
    case Pm.Prim.word_shr{}:
      {==}
    case Pm.Prim.word_cmp_fin{}:
      {==}
    case Pm.Prim.word_inc{}:
      {==}
    case Pm.Prim.word_adc{}:
      {==}
    case Pm.Prim.word_add{}:
      {==}
    case Pm.Prim.word_sub{}:
      {==}
    case Pm.Prim.word_mul_go{}:
      {==}
    case Pm.Prim.word_mul{}:
      {==}
    case Pm.Prim.word_low{}:
      {==}
    case Pm.Prim.word_pad{}:
      {==}
    case Pm.Prim.u32_lit0{}:
      {==}
    case Pm.Prim.word_shl_out_con{}:
      {==}
    case Pm.Prim.word_shl_out{}:
      {==}
    case Pm.Prim.u32_divmod_go_fin{}:
      {==}
    case Pm.Prim.u32_divmod_go_shl{}:
      {==}
    case Pm.Prim.u32_divmod_go_rec{}:
      {==}
    case Pm.Prim.u32_divmod_go{}:
      {==}
    case Pm.Prim.u32_div_fin{}:
      {==}
    case Pm.Prim.u32_div_if{}:
      {==}
    case Pm.Prim.u32_div{}:
      {==}
    case Pm.Prim.u32_mod_fin{}:
      {==}
    case Pm.Prim.u32_mod_if{}:
      {==}
    case Pm.Prim.u32_mod{}:
      {==}
    case Pm.Prim.nat_divmod_go{}:
      {==}
    case Pm.Prim.nat_divmod{}:
      {==}
    case Pm.Prim.u32_lit1{}:
      {==}
    case Pm.Prim.u32_lit_5{}:
      {==}
    case Pm.Prim.u32_lit_3{}:
      {==}
    case Pm.Prim.u32_lit_f{}:
      {==}
    case Pm.Prim.u32_lit_01{}:
      {==}
    case Pm.Prim.bool_to_u32{}:
      {==}
    case Pm.Prim.u32_log2_go{}:
      {==}
    case Pm.Prim.u32_popcount{}:
      {==}
    case Pm.Prim.u32_ctz{}:
      {==}
    case Pm.Prim.u32_log2{}:
      {==}

# primitives with the same number are the same
def id.inj(+p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.id(p) == Pm.Prim.id(q) : Nat}) -> {p == q : Pm.Prim}:
  %id.nth(p) : {_ == q : Pm.Prim}
  %Equal.sym(Nat, Pm.Prim.id(p), Pm.Prim.id(q), h) : {nth(all(), _) == q : Pm.Prim}
  id.nth(q)

# how deep the calls of the defs that p calls go
def depth(p: Pm.Prim) -> Nat:
  match p:
    case Pm.Prim.nat_add{}:
      0n
    case Pm.Prim.nat_sub{}:
      0n
    case Pm.Prim.nat_mul{}:
      1n
    case Pm.Prim.nat_double{}:
      0n
    case Pm.Prim.nat_cmp{}:
      0n
    case Pm.Prim.nat_is_eq{}:
      1n
    case Pm.Prim.nat_is_ne{}:
      1n
    case Pm.Prim.nat_is_lt{}:
      1n
    case Pm.Prim.nat_is_le{}:
      1n
    case Pm.Prim.nat_is_gt{}:
      1n
    case Pm.Prim.nat_is_ge{}:
      1n
    case Pm.Prim.nat_min{}:
      0n
    case Pm.Prim.nat_max{}:
      0n
    case Pm.Prim.word_cmp{}:
      2n
    case Pm.Prim.word_to_nat{}:
      1n
    case Pm.Prim.u32_add{}:
      5n
    case Pm.Prim.u32_sub{}:
      5n
    case Pm.Prim.u32_mul{}:
      7n
    case Pm.Prim.u32_and{}:
      2n
    case Pm.Prim.u32_or{}:
      2n
    case Pm.Prim.u32_xor{}:
      3n
    case Pm.Prim.u32_not{}:
      2n
    case Pm.Prim.u32_inc{}:
      1n
    case Pm.Prim.u32_shl{}:
      2n
    case Pm.Prim.u32_shr{}:
      2n
    case Pm.Prim.u32_shln{}:
      3n
    case Pm.Prim.u32_shrn{}:
      3n
    case Pm.Prim.u32_cmp{}:
      3n
    case Pm.Prim.u32_is_eq{}:
      4n
    case Pm.Prim.u32_is_ne{}:
      4n
    case Pm.Prim.u32_is_lt{}:
      4n
    case Pm.Prim.u32_is_le{}:
      4n
    case Pm.Prim.u32_is_gt{}:
      4n
    case Pm.Prim.u32_is_ge{}:
      4n
    case Pm.Prim.u32_is_zero{}:
      5n
    case Pm.Prim.u32_min{}:
      5n
    case Pm.Prim.u32_max{}:
      5n
    case Pm.Prim.u32_to_nat{}:
      2n
    case Pm.Prim.u32_from_nat{}:
      2n
    case Pm.Prim.byte_is_eq{}:
      3n
    case Pm.Prim.byte_from_u32{}:
      1n
    case Pm.Prim.byte_to_u32{}:
      2n
    case Pm.Prim.bool_not{}:
      0n
    case Pm.Prim.bool_and{}:
      0n
    case Pm.Prim.bool_or{}:
      0n
    case Pm.Prim.bool_xor{}:
      1n
    case Pm.Prim.bool_cmp{}:
      0n
    case Pm.Prim.bool_full_add{}:
      2n
    case Pm.Prim.bool_pick{}:
      0n
    case Pm.Prim.cmp_is_eq{}:
      0n
    case Pm.Prim.cmp_is_lt{}:
      0n
    case Pm.Prim.cmp_is_le{}:
      0n
    case Pm.Prim.cmp_is_gt{}:
      0n
    case Pm.Prim.cmp_is_ge{}:
      0n
    case Pm.Prim.word_zero{}:
      0n
    case Pm.Prim.word_not{}:
      1n
    case Pm.Prim.word_and{}:
      1n
    case Pm.Prim.word_or{}:
      1n
    case Pm.Prim.word_xor{}:
      2n
    case Pm.Prim.word_shl_put{}:
      0n
    case Pm.Prim.word_shl{}:
      1n
    case Pm.Prim.word_shr_pad{}:
      0n
    case Pm.Prim.word_shr{}:
      1n
    case Pm.Prim.word_cmp_fin{}:
      1n
    case Pm.Prim.word_inc{}:
      0n
    case Pm.Prim.word_adc{}:
      3n
    case Pm.Prim.word_add{}:
      4n
    case Pm.Prim.word_sub{}:
      4n
    case Pm.Prim.word_mul_go{}:
      5n
    case Pm.Prim.word_mul{}:
      6n
    case Pm.Prim.word_low{}:
      0n
    case Pm.Prim.word_pad{}:
      1n
    case Pm.Prim.u32_lit0{}:
      0n
    case Pm.Prim.word_shl_out_con{}:
      0n
    case Pm.Prim.word_shl_out{}:
      1n
    case Pm.Prim.u32_divmod_go_fin{}:
      6n
    case Pm.Prim.u32_divmod_go_shl{}:
      7n
    case Pm.Prim.u32_divmod_go_rec{}:
      8n
    case Pm.Prim.u32_divmod_go{}:
      9n
    case Pm.Prim.u32_div_fin{}:
      0n
    case Pm.Prim.u32_div_if{}:
      10n
    case Pm.Prim.u32_div{}:
      11n
    case Pm.Prim.u32_mod_fin{}:
      0n
    case Pm.Prim.u32_mod_if{}:
      10n
    case Pm.Prim.u32_mod{}:
      11n
    case Pm.Prim.nat_divmod_go{}:
      0n
    case Pm.Prim.nat_divmod{}:
      1n
    case Pm.Prim.u32_lit1{}:
      0n
    case Pm.Prim.u32_lit_5{}:
      0n
    case Pm.Prim.u32_lit_3{}:
      0n
    case Pm.Prim.u32_lit_f{}:
      0n
    case Pm.Prim.u32_lit_01{}:
      0n
    case Pm.Prim.bool_to_u32{}:
      1n
    case Pm.Prim.u32_log2_go{}:
      5n
    case Pm.Prim.u32_popcount{}:
      8n
    case Pm.Prim.u32_ctz{}:
      9n
    case Pm.Prim.u32_log2{}:
      6n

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
    Pm.Prim.u32_lit1{}, Pm.Prim.u32_lit_5{}, Pm.Prim.u32_lit_3{}, Pm.Prim.u32_lit_f{}, Pm.Prim.u32_lit_01{}, Pm.Prim.bool_to_u32{}, Pm.Prim.u32_log2_go{}, Pm.Prim.u32_popcount{}, Pm.Prim.u32_ctz{}, Pm.Prim.u32_log2{},
    Pm.Prim.flt{Pm.Flt.f32_bits{}}, Pm.Prim.flt{Pm.Flt.lit_2143289344{}}, Pm.Prim.flt{Pm.Flt.f32_nan{}}, Pm.Prim.flt{Pm.Flt.f32_canon_if{}}, Pm.Prim.flt{Pm.Flt.lit_2147483647{}},
    Pm.Prim.flt{Pm.Flt.lit_2139095041{}}, Pm.Prim.flt{Pm.Flt.f32_canon{}}, Pm.Prim.flt{Pm.Flt.f32_out{}}, Pm.Prim.flt{Pm.Flt.sd_cat{}}, Pm.Prim.flt{Pm.Flt.pack_of{}},
    Pm.Prim.flt{Pm.Flt.sd_high{}}, Pm.Prim.flt{Pm.Flt.sd_split{}}, Pm.Prim.flt{Pm.Flt.pack{}}, Pm.Prim.flt{Pm.Flt.inf{}}, Pm.Prim.flt{Pm.Flt.zero{}},
    Pm.Prim.flt{Pm.Flt.round_if{}}, Pm.Prim.flt{Pm.Flt.sd_is_zero{}}, Pm.Prim.flt{Pm.Flt.lit_2{}}, Pm.Prim.flt{Pm.Flt.lit_65536{}}, Pm.Prim.flt{Pm.Flt.offset{}},
    Pm.Prim.flt{Pm.Flt.bias{}}, Pm.Prim.flt{Pm.Flt.emin{}}, Pm.Prim.flt{Pm.Flt.sd_resize{}}, Pm.Prim.flt{Pm.Flt.dir_is_up{}}, Pm.Prim.flt{Pm.Flt.round_field{}},
    Pm.Prim.flt{Pm.Flt.inf_field{}}, Pm.Prim.flt{Pm.Flt.round_bits{}}, Pm.Prim.flt{Pm.Flt.round_up{}}, Pm.Prim.flt{Pm.Flt.jam{}}, Pm.Prim.flt{Pm.Flt.shr_jam_step{}},
    Pm.Prim.flt{Pm.Flt.shr_jam{}}, Pm.Prim.flt{Pm.Flt.lit_3{}}, Pm.Prim.flt{Pm.Flt.round_final{}}, Pm.Prim.flt{Pm.Flt.round_wide{}}, Pm.Prim.flt{Pm.Flt.normalize_if{}},
    Pm.Prim.flt{Pm.Flt.sd_msb_go{}}, Pm.Prim.flt{Pm.Flt.sd_msb{}}, Pm.Prim.flt{Pm.Flt.normalize{}}, Pm.Prim.flt{Pm.Flt.round{}}, Pm.Prim.flt{Pm.Flt.class_round{}},
    Pm.Prim.flt{Pm.Flt.real_resize{}}, Pm.Prim.flt{Pm.Flt.sum_diff{}}, Pm.Prim.flt{Pm.Flt.sum_signed{}}, Pm.Prim.flt{Pm.Flt.sum_align{}}, Pm.Prim.flt{Pm.Flt.sum_of{}},
    Pm.Prim.flt{Pm.Flt.sum{}}, Pm.Prim.flt{Pm.Flt.add_class{}}, Pm.Prim.flt{Pm.Flt.sd_push{}}, Pm.Prim.flt{Pm.Flt.sd_top{}}, Pm.Prim.flt{Pm.Flt.classify_of{}},
    Pm.Prim.flt{Pm.Flt.sd_is_ones{}}, Pm.Prim.flt{Pm.Flt.classify_mag{}}, Pm.Prim.flt{Pm.Flt.classify_sign{}}, Pm.Prim.flt{Pm.Flt.unpack_sign{}}, Pm.Prim.flt{Pm.Flt.unpack_of{}},
    Pm.Prim.flt{Pm.Flt.unpack{}}, Pm.Prim.flt{Pm.Flt.classify{}}, Pm.Prim.flt{Pm.Flt.add{}}, Pm.Prim.flt{Pm.Flt.f32_add{}}, Pm.Prim.flt{Pm.Flt.with_sign{}},
    Pm.Prim.flt{Pm.Flt.width{}}, Pm.Prim.flt{Pm.Flt.neg{}}, Pm.Prim.flt{Pm.Flt.sub{}}, Pm.Prim.flt{Pm.Flt.f32_sub{}}, Pm.Prim.flt{Pm.Flt.real_mul{}},
    Pm.Prim.flt{Pm.Flt.mul_of{}}, Pm.Prim.flt{Pm.Flt.class_sign{}}, Pm.Prim.flt{Pm.Flt.mul_class{}}, Pm.Prim.flt{Pm.Flt.mul{}}, Pm.Prim.flt{Pm.Flt.f32_mul{}},
    Pm.Prim.flt{Pm.Flt.real_div_of{}}, Pm.Prim.flt{Pm.Flt.sd_divmod_fin{}}, Pm.Prim.flt{Pm.Flt.sd_divmod_shl{}}, Pm.Prim.flt{Pm.Flt.sd_divmod_rec{}}, Pm.Prim.flt{Pm.Flt.sd_divmod{}},
    Pm.Prim.flt{Pm.Flt.real_div{}}, Pm.Prim.flt{Pm.Flt.div_of{}}, Pm.Prim.flt{Pm.Flt.div_class{}}, Pm.Prim.flt{Pm.Flt.div{}}, Pm.Prim.flt{Pm.Flt.f32_div{}},
    Pm.Prim.flt{Pm.Flt.real_sqrt_of{}}, Pm.Prim.flt{Pm.Flt.isqrt_step{}}, Pm.Prim.flt{Pm.Flt.isqrt{}}, Pm.Prim.flt{Pm.Flt.real_sqrt{}}, Pm.Prim.flt{Pm.Flt.sqrt_num{}},
    Pm.Prim.flt{Pm.Flt.sqrt_class{}}, Pm.Prim.flt{Pm.Flt.sqrt{}}, Pm.Prim.flt{Pm.Flt.f32_sqrt{}}, Pm.Prim.flt{Pm.Flt.lsb{}}, Pm.Prim.flt{Pm.Flt.real_integral_of{}},
    Pm.Prim.flt{Pm.Flt.real_integral{}}, Pm.Prim.flt{Pm.Flt.integral_class{}}, Pm.Prim.flt{Pm.Flt.integral{}}, Pm.Prim.flt{Pm.Flt.f32_floor{}}, Pm.Prim.flt{Pm.Flt.f32_ceil{}},
    Pm.Prim.flt{Pm.Flt.f32_trunc{}}, Pm.Prim.flt{Pm.Flt.convert_u{}}, Pm.Prim.flt{Pm.Flt.f32_convert{}}]

def nth(ps: List<&2, Pm.Prim>, n: Nat) -> Pm.Prim:
  match ps n:
    case Nil{} _:
      Pm.Prim.nat_add{}
    case Con{p, _} 0n:
      p
    case Con{_, rest} 1n+m:
      nth(rest, m)

def flt.nth(f: Pm.Flt) -> {nth(all(), Pm.Prim.id(Pm.Prim.flt{f})) == Pm.Prim.flt{f} : Pm.Prim}:
  match f:
    case Pm.Flt.f32_bits{}:
      {==}
    case Pm.Flt.lit_2143289344{}:
      {==}
    case Pm.Flt.f32_nan{}:
      {==}
    case Pm.Flt.f32_canon_if{}:
      {==}
    case Pm.Flt.lit_2147483647{}:
      {==}
    case Pm.Flt.lit_2139095041{}:
      {==}
    case Pm.Flt.f32_canon{}:
      {==}
    case Pm.Flt.f32_out{}:
      {==}
    case Pm.Flt.sd_cat{}:
      {==}
    case Pm.Flt.pack_of{}:
      {==}
    case Pm.Flt.sd_high{}:
      {==}
    case Pm.Flt.sd_split{}:
      {==}
    case Pm.Flt.pack{}:
      {==}
    case Pm.Flt.inf{}:
      {==}
    case Pm.Flt.zero{}:
      {==}
    case Pm.Flt.round_if{}:
      {==}
    case Pm.Flt.sd_is_zero{}:
      {==}
    case Pm.Flt.lit_2{}:
      {==}
    case Pm.Flt.lit_65536{}:
      {==}
    case Pm.Flt.offset{}:
      {==}
    case Pm.Flt.bias{}:
      {==}
    case Pm.Flt.emin{}:
      {==}
    case Pm.Flt.sd_resize{}:
      {==}
    case Pm.Flt.dir_is_up{}:
      {==}
    case Pm.Flt.round_field{}:
      {==}
    case Pm.Flt.inf_field{}:
      {==}
    case Pm.Flt.round_bits{}:
      {==}
    case Pm.Flt.round_up{}:
      {==}
    case Pm.Flt.jam{}:
      {==}
    case Pm.Flt.shr_jam_step{}:
      {==}
    case Pm.Flt.shr_jam{}:
      {==}
    case Pm.Flt.lit_3{}:
      {==}
    case Pm.Flt.round_final{}:
      {==}
    case Pm.Flt.round_wide{}:
      {==}
    case Pm.Flt.normalize_if{}:
      {==}
    case Pm.Flt.sd_msb_go{}:
      {==}
    case Pm.Flt.sd_msb{}:
      {==}
    case Pm.Flt.normalize{}:
      {==}
    case Pm.Flt.round{}:
      {==}
    case Pm.Flt.class_round{}:
      {==}
    case Pm.Flt.real_resize{}:
      {==}
    case Pm.Flt.sum_diff{}:
      {==}
    case Pm.Flt.sum_signed{}:
      {==}
    case Pm.Flt.sum_align{}:
      {==}
    case Pm.Flt.sum_of{}:
      {==}
    case Pm.Flt.sum{}:
      {==}
    case Pm.Flt.add_class{}:
      {==}
    case Pm.Flt.sd_push{}:
      {==}
    case Pm.Flt.sd_top{}:
      {==}
    case Pm.Flt.classify_of{}:
      {==}
    case Pm.Flt.sd_is_ones{}:
      {==}
    case Pm.Flt.classify_mag{}:
      {==}
    case Pm.Flt.classify_sign{}:
      {==}
    case Pm.Flt.unpack_sign{}:
      {==}
    case Pm.Flt.unpack_of{}:
      {==}
    case Pm.Flt.unpack{}:
      {==}
    case Pm.Flt.classify{}:
      {==}
    case Pm.Flt.add{}:
      {==}
    case Pm.Flt.f32_add{}:
      {==}
    case Pm.Flt.with_sign{}:
      {==}
    case Pm.Flt.width{}:
      {==}
    case Pm.Flt.neg{}:
      {==}
    case Pm.Flt.sub{}:
      {==}
    case Pm.Flt.f32_sub{}:
      {==}
    case Pm.Flt.real_mul{}:
      {==}
    case Pm.Flt.mul_of{}:
      {==}
    case Pm.Flt.class_sign{}:
      {==}
    case Pm.Flt.mul_class{}:
      {==}
    case Pm.Flt.mul{}:
      {==}
    case Pm.Flt.f32_mul{}:
      {==}
    case Pm.Flt.real_div_of{}:
      {==}
    case Pm.Flt.sd_divmod_fin{}:
      {==}
    case Pm.Flt.sd_divmod_shl{}:
      {==}
    case Pm.Flt.sd_divmod_rec{}:
      {==}
    case Pm.Flt.sd_divmod{}:
      {==}
    case Pm.Flt.real_div{}:
      {==}
    case Pm.Flt.div_of{}:
      {==}
    case Pm.Flt.div_class{}:
      {==}
    case Pm.Flt.div{}:
      {==}
    case Pm.Flt.f32_div{}:
      {==}
    case Pm.Flt.real_sqrt_of{}:
      {==}
    case Pm.Flt.isqrt_step{}:
      {==}
    case Pm.Flt.isqrt{}:
      {==}
    case Pm.Flt.real_sqrt{}:
      {==}
    case Pm.Flt.sqrt_num{}:
      {==}
    case Pm.Flt.sqrt_class{}:
      {==}
    case Pm.Flt.sqrt{}:
      {==}
    case Pm.Flt.f32_sqrt{}:
      {==}
    case Pm.Flt.lsb{}:
      {==}
    case Pm.Flt.real_integral_of{}:
      {==}
    case Pm.Flt.real_integral{}:
      {==}
    case Pm.Flt.integral_class{}:
      {==}
    case Pm.Flt.integral{}:
      {==}
    case Pm.Flt.f32_floor{}:
      {==}
    case Pm.Flt.f32_ceil{}:
      {==}
    case Pm.Flt.f32_trunc{}:
      {==}
    case Pm.Flt.convert_u{}:
      {==}
    case Pm.Flt.f32_convert{}:
      {==}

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
    case Pm.Prim.flt{f}:
      flt.nth(f)

# primitives with the same number are the same
def id.inj(+p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.id(p) == Pm.Prim.id(q) : Nat}) -> {p == q : Pm.Prim}:
  %id.nth(p) : {_ == q : Pm.Prim}
  %Equal.sym(Nat, Pm.Prim.id(p), Pm.Prim.id(q), h) : {nth(all(), _) == q : Pm.Prim}
  id.nth(q)

# how deep the calls of the defs that p calls go
def flt.depth(f: Pm.Flt) -> Nat:
  match f:
    case Pm.Flt.f32_bits{}:
      0n
    case Pm.Flt.lit_2143289344{}:
      0n
    case Pm.Flt.f32_nan{}:
      1n
    case Pm.Flt.f32_canon_if{}:
      2n
    case Pm.Flt.lit_2147483647{}:
      0n
    case Pm.Flt.lit_2139095041{}:
      0n
    case Pm.Flt.f32_canon{}:
      5n
    case Pm.Flt.f32_out{}:
      6n
    case Pm.Flt.sd_cat{}:
      0n
    case Pm.Flt.pack_of{}:
      1n
    case Pm.Flt.sd_high{}:
      0n
    case Pm.Flt.sd_split{}:
      1n
    case Pm.Flt.pack{}:
      2n
    case Pm.Flt.inf{}:
      3n
    case Pm.Flt.zero{}:
      3n
    case Pm.Flt.round_if{}:
      0n
    case Pm.Flt.sd_is_zero{}:
      3n
    case Pm.Flt.lit_2{}:
      0n
    case Pm.Flt.lit_65536{}:
      0n
    case Pm.Flt.offset{}:
      1n
    case Pm.Flt.bias{}:
      6n
    case Pm.Flt.emin{}:
      7n
    case Pm.Flt.sd_resize{}:
      1n
    case Pm.Flt.dir_is_up{}:
      1n
    case Pm.Flt.round_field{}:
      4n
    case Pm.Flt.inf_field{}:
      6n
    case Pm.Flt.round_bits{}:
      7n
    case Pm.Flt.round_up{}:
      8n
    case Pm.Flt.jam{}:
      1n
    case Pm.Flt.shr_jam_step{}:
      2n
    case Pm.Flt.shr_jam{}:
      3n
    case Pm.Flt.lit_3{}:
      0n
    case Pm.Flt.round_final{}:
      9n
    case Pm.Flt.round_wide{}:
      10n
    case Pm.Flt.normalize_if{}:
      0n
    case Pm.Flt.sd_msb_go{}:
      0n
    case Pm.Flt.sd_msb{}:
      1n
    case Pm.Flt.normalize{}:
      6n
    case Pm.Flt.round{}:
      11n
    case Pm.Flt.class_round{}:
      12n
    case Pm.Flt.real_resize{}:
      2n
    case Pm.Flt.sum_diff{}:
      5n
    case Pm.Flt.sum_signed{}:
      6n
    case Pm.Flt.sum_align{}:
      7n
    case Pm.Flt.sum_of{}:
      8n
    case Pm.Flt.sum{}:
      9n
    case Pm.Flt.add_class{}:
      10n
    case Pm.Flt.sd_push{}:
      0n
    case Pm.Flt.sd_top{}:
      1n
    case Pm.Flt.classify_of{}:
      8n
    case Pm.Flt.sd_is_ones{}:
      3n
    case Pm.Flt.classify_mag{}:
      9n
    case Pm.Flt.classify_sign{}:
      10n
    case Pm.Flt.unpack_sign{}:
      1n
    case Pm.Flt.unpack_of{}:
      2n
    case Pm.Flt.unpack{}:
      3n
    case Pm.Flt.classify{}:
      11n
    case Pm.Flt.add{}:
      13n
    case Pm.Flt.f32_add{}:
      14n
    case Pm.Flt.with_sign{}:
      3n
    case Pm.Flt.width{}:
      1n
    case Pm.Flt.neg{}:
      4n
    case Pm.Flt.sub{}:
      14n
    case Pm.Flt.f32_sub{}:
      15n
    case Pm.Flt.real_mul{}:
      7n
    case Pm.Flt.mul_of{}:
      8n
    case Pm.Flt.class_sign{}:
      0n
    case Pm.Flt.mul_class{}:
      9n
    case Pm.Flt.mul{}:
      13n
    case Pm.Flt.f32_mul{}:
      14n
    case Pm.Flt.real_div_of{}:
      4n
    case Pm.Flt.sd_divmod_fin{}:
      5n
    case Pm.Flt.sd_divmod_shl{}:
      6n
    case Pm.Flt.sd_divmod_rec{}:
      7n
    case Pm.Flt.sd_divmod{}:
      8n
    case Pm.Flt.real_div{}:
      9n
    case Pm.Flt.div_of{}:
      10n
    case Pm.Flt.div_class{}:
      11n
    case Pm.Flt.div{}:
      13n
    case Pm.Flt.f32_div{}:
      14n
    case Pm.Flt.real_sqrt_of{}:
      4n
    case Pm.Flt.isqrt_step{}:
      5n
    case Pm.Flt.isqrt{}:
      6n
    case Pm.Flt.real_sqrt{}:
      7n
    case Pm.Flt.sqrt_num{}:
      8n
    case Pm.Flt.sqrt_class{}:
      9n
    case Pm.Flt.sqrt{}:
      13n
    case Pm.Flt.f32_sqrt{}:
      14n
    case Pm.Flt.lsb{}:
      0n
    case Pm.Flt.real_integral_of{}:
      2n
    case Pm.Flt.real_integral{}:
      6n
    case Pm.Flt.integral_class{}:
      7n
    case Pm.Flt.integral{}:
      13n
    case Pm.Flt.f32_floor{}:
      14n
    case Pm.Flt.f32_ceil{}:
      14n
    case Pm.Flt.f32_trunc{}:
      14n
    case Pm.Flt.convert_u{}:
      12n
    case Pm.Flt.f32_convert{}:
      13n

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
    case Pm.Prim.flt{f}:
      flt.depth(f)

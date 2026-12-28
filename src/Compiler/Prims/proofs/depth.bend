# Prims: the depth is enough
# ==========================
#
# Each primitive has a rank: more than those of the defs that it calls. A check
# that is as deep as the ranks say does not change when it goes deeper.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./same.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F
import ./sound.bend as So

def le(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _:
      True{}
    case 1n+_ 0n:
      False{}
    case 1n+x 1n+y:
      le(x, y)

def le.trans(a: Nat, b: Nat, c: Nat, +h: {le(a, b) == True{} : Bool}, +g: {le(b, c) == True{} : Bool}) -> {le(a, c) == True{} : Bool}:
  match a b c:
    case 0n +b0 +c0:
      {==}
    case 1n++x 0n +c0:
      K.ff({le(1n+x, c0) == True{} : Bool}, h)
    case 1n++x 1n++y 0n:
      K.ff({False{} == True{} : Bool}, g)
    case 1n++x 1n++y 1n++z:
      le.trans(x, y, z, h, g)

# the ranks of ps are at most n
def ranks(ps: List<&2, Pm.Prim>, +n: Nat) -> Bool:
  match ps n:
    case Nil{} _:
      True{}
    case Con{_, _} 0n:
      False{}
    case Con{p, rest} 1n++m:
      Pm.Bool.all(le(I.depth(p), m), u => ranks(rest, 1n+m))

def ranks.up(ps: List<&2, Pm.Prim>, +a: Nat, +b: Nat, +h: {ranks(ps, a) == True{} : Bool}, +g: {le(a, b) == True{} : Bool}) -> {ranks(ps, b) == True{} : Bool}:
  match ps a b:
    case Nil{} +a0 +b0:
      {==}
    case Con{+p, +rest} 0n +b0:
      K.ff({ranks(Con{p, rest}, b0) == True{} : Bool}, h)
    case Con{+p, +rest} 1n++x 0n:
      K.ff({False{} == True{} : Bool}, g)
    case Con{+p, +rest} 1n++x 1n++y:
      +h1 = S.all.l(le(I.depth(p), x), u => ranks(rest, 1n+x), h)
      +h2 = S.all.r(le(I.depth(p), x), u => ranks(rest, 1n+x), h)
      %Equal.sym(Bool, le(I.depth(p), y), True{}, le.trans(I.depth(p), x, y, h1, g)) : {Pm.Bool.all(_, u => ranks(rest, 1n+y)) == True{} : Bool}
      ranks.up(rest, 1n+x, 1n+y, h2, g)

def us.flt(f: Pm.Flt) -> {ranks(G.us(Pm.Prim.flt{f}), I.flt.depth(f)) == True{} : Bool}:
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

# the defs that p calls have smaller ranks
def us.depth(p: Pm.Prim) -> {ranks(G.us(p), I.depth(p)) == True{} : Bool}:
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
      us.flt(f)

def top.flt(f: Pm.Flt) -> {le(I.flt.depth(f), Pm.Prims.depth()) == True{} : Bool}:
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

def depth.top(p: Pm.Prim) -> {le(I.depth(p), Pm.Prims.depth()) == True{} : Bool}:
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
      top.flt(f)

def us.ranks(+p: Pm.Prim, +n: Nat, h: {le(I.depth(p), n) == True{} : Bool}) -> {ranks(G.us(p), n) == True{} : Bool}:
  ranks.up(G.us(p), I.depth(p), n, us.depth(p), h)

# Answers that are the same
# -------------------------

def is.same.if(b: Bool, +q: Pm.Prim, +p: Pm.Prim, -us: List<&2, Pm.Prim>, -es: List<&2, List<&2, Word(8n)>>, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool,
  hb: {Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)) == b : Bool}, hu: {us == G.us(q) : List<&2, Pm.Prim>}, ih: @+e: {us == G.us(p) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Bool.all(b, u => ga(us, es)) == Pm.Bool.all(b, u => gb(us, es)) : Bool}:
  match b:
    case True{}:
      ih((%I.id.inj(q, p, S.nat.eq(Pm.Prim.id(q), Pm.Prim.id(p), hb)) : {us == G.us(_) : List<&2, Pm.Prim>}; hu))
    case False{}:
      {==}

# the answer whether f is p is the same with ga and with gb, when they say the
# same of the defs that f calls. R: what is known of the names of these defs
def is.same(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Us(f), hr: R(So.calls(f)), ih: @+us: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> R(es) -> @+e: {us == G.us(p) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Fit.is(f, p, ga) == Pm.Fit.is(f, p, gb) : Bool}:
  match f:
    case None{}:
      {==}
    case Some{Pm.Fit{+q, +us, +es}}:
      is.same.if(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), q, p, us, es, ga, gb, {==}, hf, e => ih(us, es, hr, e))

def all.same(-a: Bool, -b: Bool, -c: Bool, -d: Bool, h: {a == b : Bool}, g: {c == d : Bool}) -> {Pm.Bool.all(a, u => c) == Pm.Bool.all(b, u => d) : Bool}:
  %h : {Pm.Bool.all(a, u => c) == Pm.Bool.all(_, u => d) : Bool}
  %g : {Pm.Bool.all(a, u => c) == Pm.Bool.all(a, u => _) : Bool}
  {==}

def ranks.of(-us: List<&2, Pm.Prim>, -p: Pm.Prim, -n: Nat, h: {ranks(G.us(p), n) == True{} : Bool}, e: {us == G.us(p) : List<&2, Pm.Prim>}) -> {ranks(us, n) == True{} : Bool}:
  %Equal.sym(List<&2, Pm.Prim>, us, G.us(p), e) : {ranks(_, n) == True{} : Bool}
  h

# two depths that are enough give the same answer
def fuel(+px: List<&2, Word(8n)>, n: Nat, m: Nat, +t: Nm.Trie<Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +hn: {ranks(ps, n) == True{} : Bool}, +hm: {ranks(ps, m) == True{} : Bool}) ->
  {Pm.Prims.are(px, n, t, ps, cs) == Pm.Prims.are(px, m, t, ps, cs) : Bool}:
  match n m ps cs:
    case 0n 0n +ps0 +cs0:
      {==}
    case 0n 1n++y Nil{} Nil{}:
      {==}
    case 0n 1n++y Nil{} Con{+c, +cs2}:
      {==}
    case 0n 1n++y Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(px, 0n, t, Con{p, ps2}, cs0) == Pm.Prims.are(px, 1n+y, t, Con{p, ps2}, cs0) : Bool}, hn)
    case 1n++x 0n Nil{} Nil{}:
      {==}
    case 1n++x 0n Nil{} Con{+c, +cs2}:
      {==}
    case 1n++x 0n Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(px, 1n+x, t, Con{p, ps2}, cs0) == Pm.Prims.are(px, 0n, t, Con{p, ps2}, cs0) : Bool}, hm)
    case 1n++x 1n++y Nil{} Nil{}:
      {==}
    case 1n++x 1n++y Nil{} Con{+c, +cs2}:
      {==}
    case 1n++x 1n++y Con{+p, +ps2} Nil{}:
      {==}
    case 1n++x 1n++y Con{+p, +ps2} Con{+c, +cs2}:
      +dx = le(I.depth(p), x)
      +dy = le(I.depth(p), y)
      +rx = us.ranks(p, x, S.all.l(dx, u => ranks(ps2, 1n+x), hn))
      +ry = us.ranks(p, y, S.all.l(dy, u => ranks(ps2, 1n+y), hm))
      all.same(Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, x, t, vs, es)), Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, y, t, vs, es)), Pm.Prims.are(px, 1n+x, t, ps2, cs2), Pm.Prims.are(px, 1n+y, t, ps2, cs2),
        is.same(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, x, t, vs, es), vs => es => Pm.Prims.are(px, y, t, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Unit, F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), Unit{},
          vs => es => r => e => fuel(px, x, y, t, vs, es, ranks.of(vs, p, x, rx, e), ranks.of(vs, p, y, ry, e))),
        fuel(px, 1n+x, 1n+y, t, ps2, cs2, S.all.r(dx, u => ranks(ps2, 1n+x), hn), S.all.r(dy, u => ranks(ps2, 1n+y), hm)))

# Prims: the numbers of the primitives
# ====================================

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../impl.bend as Pm
import ../../../Shared/proofs/nums.bend as Nu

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
    Pm.Prim.flt{Pm.Flt.f32_trunc{}}, Pm.Prim.flt{Pm.Flt.convert_u{}}, Pm.Prim.flt{Pm.Flt.f32_convert{}}, Pm.Prim.flt{Pm.Flt.sum_order{}}]

def nth(ps: List<&2, Pm.Prim>, n: Nat) -> Pm.Prim:
  match ps n:
    case Nil{} _:
      Pm.Prim.nat_add{}
    case Con{p, _} 0n:
      p
    case Con{_, rest} 1n+m:
      nth(rest, m)

type At<-p: Pm.Prim> is Data:
  At{n: Nat, en: {n == Pm.Prim.id(p) : Nat}, e: {nth(all(), n) == p : Pm.Prim}}

def flt.at(f: Pm.Flt) -> At<Pm.Prim.flt{f}>:
  match f:
    case Pm.Flt.f32_bits{}:
      At{Nu.n97(), {==}, {==}}
    case Pm.Flt.lit_2143289344{}:
      At{Nu.n98(), {==}, {==}}
    case Pm.Flt.f32_nan{}:
      At{Nu.n99(), {==}, {==}}
    case Pm.Flt.f32_canon_if{}:
      At{Nu.n100(), {==}, {==}}
    case Pm.Flt.lit_2147483647{}:
      At{Nu.n101(), {==}, {==}}
    case Pm.Flt.lit_2139095041{}:
      At{Nu.n102(), {==}, {==}}
    case Pm.Flt.f32_canon{}:
      At{Nu.n103(), {==}, {==}}
    case Pm.Flt.f32_out{}:
      At{Nu.n104(), {==}, {==}}
    case Pm.Flt.sd_cat{}:
      At{Nu.n105(), {==}, {==}}
    case Pm.Flt.pack_of{}:
      At{Nu.n106(), {==}, {==}}
    case Pm.Flt.sd_high{}:
      At{Nu.n107(), {==}, {==}}
    case Pm.Flt.sd_split{}:
      At{Nu.n108(), {==}, {==}}
    case Pm.Flt.pack{}:
      At{Nu.n109(), {==}, {==}}
    case Pm.Flt.inf{}:
      At{Nu.n110(), {==}, {==}}
    case Pm.Flt.zero{}:
      At{Nu.n111(), {==}, {==}}
    case Pm.Flt.round_if{}:
      At{Nu.n112(), {==}, {==}}
    case Pm.Flt.sd_is_zero{}:
      At{Nu.n113(), {==}, {==}}
    case Pm.Flt.lit_2{}:
      At{Nu.n114(), {==}, {==}}
    case Pm.Flt.lit_65536{}:
      At{Nu.n115(), {==}, {==}}
    case Pm.Flt.offset{}:
      At{Nu.n116(), {==}, {==}}
    case Pm.Flt.bias{}:
      At{Nu.n117(), {==}, {==}}
    case Pm.Flt.emin{}:
      At{Nu.n118(), {==}, {==}}
    case Pm.Flt.sd_resize{}:
      At{Nu.n119(), {==}, {==}}
    case Pm.Flt.dir_is_up{}:
      At{Nu.n120(), {==}, {==}}
    case Pm.Flt.round_field{}:
      At{Nu.n121(), {==}, {==}}
    case Pm.Flt.inf_field{}:
      At{Nu.n122(), {==}, {==}}
    case Pm.Flt.round_bits{}:
      At{Nu.n123(), {==}, {==}}
    case Pm.Flt.round_up{}:
      At{Nu.n124(), {==}, {==}}
    case Pm.Flt.jam{}:
      At{Nu.n125(), {==}, {==}}
    case Pm.Flt.shr_jam_step{}:
      At{Nu.n126(), {==}, {==}}
    case Pm.Flt.shr_jam{}:
      At{Nu.n127(), {==}, {==}}
    case Pm.Flt.lit_3{}:
      At{Nu.n128(), {==}, {==}}
    case Pm.Flt.round_final{}:
      At{Nu.n129(), {==}, {==}}
    case Pm.Flt.round_wide{}:
      At{Nu.n130(), {==}, {==}}
    case Pm.Flt.normalize_if{}:
      At{Nu.n131(), {==}, {==}}
    case Pm.Flt.sd_msb_go{}:
      At{Nu.n132(), {==}, {==}}
    case Pm.Flt.sd_msb{}:
      At{Nu.n133(), {==}, {==}}
    case Pm.Flt.normalize{}:
      At{Nu.n134(), {==}, {==}}
    case Pm.Flt.round{}:
      At{Nu.n135(), {==}, {==}}
    case Pm.Flt.class_round{}:
      At{Nu.n136(), {==}, {==}}
    case Pm.Flt.real_resize{}:
      At{Nu.n137(), {==}, {==}}
    case Pm.Flt.sum_diff{}:
      At{Nu.n138(), {==}, {==}}
    case Pm.Flt.sum_signed{}:
      At{Nu.n139(), {==}, {==}}
    case Pm.Flt.sum_align{}:
      At{Nu.n140(), {==}, {==}}
    case Pm.Flt.sum_of{}:
      At{Nu.n141(), {==}, {==}}
    case Pm.Flt.sum{}:
      At{Nu.n142(), {==}, {==}}
    case Pm.Flt.add_class{}:
      At{Nu.n143(), {==}, {==}}
    case Pm.Flt.sd_push{}:
      At{Nu.n144(), {==}, {==}}
    case Pm.Flt.sd_top{}:
      At{Nu.n145(), {==}, {==}}
    case Pm.Flt.classify_of{}:
      At{Nu.n146(), {==}, {==}}
    case Pm.Flt.sd_is_ones{}:
      At{Nu.n147(), {==}, {==}}
    case Pm.Flt.classify_mag{}:
      At{Nu.n148(), {==}, {==}}
    case Pm.Flt.classify_sign{}:
      At{Nu.n149(), {==}, {==}}
    case Pm.Flt.unpack_sign{}:
      At{Nu.n150(), {==}, {==}}
    case Pm.Flt.unpack_of{}:
      At{Nu.n151(), {==}, {==}}
    case Pm.Flt.unpack{}:
      At{Nu.n152(), {==}, {==}}
    case Pm.Flt.classify{}:
      At{Nu.n153(), {==}, {==}}
    case Pm.Flt.add{}:
      At{Nu.n154(), {==}, {==}}
    case Pm.Flt.f32_add{}:
      At{Nu.n155(), {==}, {==}}
    case Pm.Flt.with_sign{}:
      At{Nu.n156(), {==}, {==}}
    case Pm.Flt.width{}:
      At{Nu.n157(), {==}, {==}}
    case Pm.Flt.neg{}:
      At{Nu.n158(), {==}, {==}}
    case Pm.Flt.sub{}:
      At{Nu.n159(), {==}, {==}}
    case Pm.Flt.f32_sub{}:
      At{Nu.n160(), {==}, {==}}
    case Pm.Flt.real_mul{}:
      At{Nu.n161(), {==}, {==}}
    case Pm.Flt.mul_of{}:
      At{Nu.n162(), {==}, {==}}
    case Pm.Flt.class_sign{}:
      At{Nu.n163(), {==}, {==}}
    case Pm.Flt.mul_class{}:
      At{Nu.n164(), {==}, {==}}
    case Pm.Flt.mul{}:
      At{Nu.n165(), {==}, {==}}
    case Pm.Flt.f32_mul{}:
      At{Nu.n166(), {==}, {==}}
    case Pm.Flt.real_div_of{}:
      At{Nu.n167(), {==}, {==}}
    case Pm.Flt.sd_divmod_fin{}:
      At{Nu.n168(), {==}, {==}}
    case Pm.Flt.sd_divmod_shl{}:
      At{Nu.n169(), {==}, {==}}
    case Pm.Flt.sd_divmod_rec{}:
      At{Nu.n170(), {==}, {==}}
    case Pm.Flt.sd_divmod{}:
      At{Nu.n171(), {==}, {==}}
    case Pm.Flt.real_div{}:
      At{Nu.n172(), {==}, {==}}
    case Pm.Flt.div_of{}:
      At{Nu.n173(), {==}, {==}}
    case Pm.Flt.div_class{}:
      At{Nu.n174(), {==}, {==}}
    case Pm.Flt.div{}:
      At{Nu.n175(), {==}, {==}}
    case Pm.Flt.f32_div{}:
      At{Nu.n176(), {==}, {==}}
    case Pm.Flt.real_sqrt_of{}:
      At{Nu.n177(), {==}, {==}}
    case Pm.Flt.isqrt_step{}:
      At{Nu.n178(), {==}, {==}}
    case Pm.Flt.isqrt{}:
      At{Nu.n179(), {==}, {==}}
    case Pm.Flt.real_sqrt{}:
      At{Nu.n180(), {==}, {==}}
    case Pm.Flt.sqrt_num{}:
      At{Nu.n181(), {==}, {==}}
    case Pm.Flt.sqrt_class{}:
      At{Nu.n182(), {==}, {==}}
    case Pm.Flt.sqrt{}:
      At{Nu.n183(), {==}, {==}}
    case Pm.Flt.f32_sqrt{}:
      At{Nu.n184(), {==}, {==}}
    case Pm.Flt.lsb{}:
      At{Nu.n185(), {==}, {==}}
    case Pm.Flt.real_integral_of{}:
      At{Nu.n186(), {==}, {==}}
    case Pm.Flt.real_integral{}:
      At{Nu.n187(), {==}, {==}}
    case Pm.Flt.integral_class{}:
      At{Nu.n188(), {==}, {==}}
    case Pm.Flt.integral{}:
      At{Nu.n189(), {==}, {==}}
    case Pm.Flt.f32_floor{}:
      At{Nu.n190(), {==}, {==}}
    case Pm.Flt.f32_ceil{}:
      At{Nu.n191(), {==}, {==}}
    case Pm.Flt.f32_trunc{}:
      At{Nu.n192(), {==}, {==}}
    case Pm.Flt.convert_u{}:
      At{Nu.n193(), {==}, {==}}
    case Pm.Flt.f32_convert{}:
      At{Nu.n194(), {==}, {==}}
    case Pm.Flt.sum_order{}:
      At{Nu.n195(), {==}, {==}}

def prim.at(p: Pm.Prim) -> At<p>:
  match p:
    case Pm.Prim.nat_add{}:
      At{0n, {==}, {==}}
    case Pm.Prim.nat_sub{}:
      At{1n, {==}, {==}}
    case Pm.Prim.nat_mul{}:
      At{2n, {==}, {==}}
    case Pm.Prim.nat_double{}:
      At{3n, {==}, {==}}
    case Pm.Prim.nat_cmp{}:
      At{4n, {==}, {==}}
    case Pm.Prim.nat_is_eq{}:
      At{5n, {==}, {==}}
    case Pm.Prim.nat_is_ne{}:
      At{6n, {==}, {==}}
    case Pm.Prim.nat_is_lt{}:
      At{7n, {==}, {==}}
    case Pm.Prim.nat_is_le{}:
      At{8n, {==}, {==}}
    case Pm.Prim.nat_is_gt{}:
      At{9n, {==}, {==}}
    case Pm.Prim.nat_is_ge{}:
      At{10n, {==}, {==}}
    case Pm.Prim.nat_min{}:
      At{11n, {==}, {==}}
    case Pm.Prim.nat_max{}:
      At{12n, {==}, {==}}
    case Pm.Prim.word_cmp{}:
      At{13n, {==}, {==}}
    case Pm.Prim.word_to_nat{}:
      At{14n, {==}, {==}}
    case Pm.Prim.u32_add{}:
      At{15n, {==}, {==}}
    case Pm.Prim.u32_sub{}:
      At{Nu.n16(), {==}, {==}}
    case Pm.Prim.u32_mul{}:
      At{Nu.n17(), {==}, {==}}
    case Pm.Prim.u32_and{}:
      At{Nu.n18(), {==}, {==}}
    case Pm.Prim.u32_or{}:
      At{Nu.n19(), {==}, {==}}
    case Pm.Prim.u32_xor{}:
      At{Nu.n20(), {==}, {==}}
    case Pm.Prim.u32_not{}:
      At{Nu.n21(), {==}, {==}}
    case Pm.Prim.u32_inc{}:
      At{Nu.n22(), {==}, {==}}
    case Pm.Prim.u32_shl{}:
      At{Nu.n23(), {==}, {==}}
    case Pm.Prim.u32_shr{}:
      At{Nu.n24(), {==}, {==}}
    case Pm.Prim.u32_shln{}:
      At{Nu.n25(), {==}, {==}}
    case Pm.Prim.u32_shrn{}:
      At{Nu.n26(), {==}, {==}}
    case Pm.Prim.u32_cmp{}:
      At{Nu.n27(), {==}, {==}}
    case Pm.Prim.u32_is_eq{}:
      At{Nu.n28(), {==}, {==}}
    case Pm.Prim.u32_is_ne{}:
      At{Nu.n29(), {==}, {==}}
    case Pm.Prim.u32_is_lt{}:
      At{Nu.n30(), {==}, {==}}
    case Pm.Prim.u32_is_le{}:
      At{Nu.n31(), {==}, {==}}
    case Pm.Prim.u32_is_gt{}:
      At{Nu.n32(), {==}, {==}}
    case Pm.Prim.u32_is_ge{}:
      At{Nu.n33(), {==}, {==}}
    case Pm.Prim.u32_is_zero{}:
      At{Nu.n34(), {==}, {==}}
    case Pm.Prim.u32_min{}:
      At{Nu.n35(), {==}, {==}}
    case Pm.Prim.u32_max{}:
      At{Nu.n36(), {==}, {==}}
    case Pm.Prim.u32_to_nat{}:
      At{Nu.n37(), {==}, {==}}
    case Pm.Prim.u32_from_nat{}:
      At{Nu.n38(), {==}, {==}}
    case Pm.Prim.byte_is_eq{}:
      At{Nu.n39(), {==}, {==}}
    case Pm.Prim.byte_from_u32{}:
      At{Nu.n40(), {==}, {==}}
    case Pm.Prim.byte_to_u32{}:
      At{Nu.n41(), {==}, {==}}
    case Pm.Prim.bool_not{}:
      At{Nu.n42(), {==}, {==}}
    case Pm.Prim.bool_and{}:
      At{Nu.n43(), {==}, {==}}
    case Pm.Prim.bool_or{}:
      At{Nu.n44(), {==}, {==}}
    case Pm.Prim.bool_xor{}:
      At{Nu.n45(), {==}, {==}}
    case Pm.Prim.bool_cmp{}:
      At{Nu.n46(), {==}, {==}}
    case Pm.Prim.bool_full_add{}:
      At{Nu.n47(), {==}, {==}}
    case Pm.Prim.bool_pick{}:
      At{Nu.n48(), {==}, {==}}
    case Pm.Prim.cmp_is_eq{}:
      At{Nu.n49(), {==}, {==}}
    case Pm.Prim.cmp_is_lt{}:
      At{Nu.n50(), {==}, {==}}
    case Pm.Prim.cmp_is_le{}:
      At{Nu.n51(), {==}, {==}}
    case Pm.Prim.cmp_is_gt{}:
      At{Nu.n52(), {==}, {==}}
    case Pm.Prim.cmp_is_ge{}:
      At{Nu.n53(), {==}, {==}}
    case Pm.Prim.word_zero{}:
      At{Nu.n54(), {==}, {==}}
    case Pm.Prim.word_not{}:
      At{Nu.n55(), {==}, {==}}
    case Pm.Prim.word_and{}:
      At{Nu.n56(), {==}, {==}}
    case Pm.Prim.word_or{}:
      At{Nu.n57(), {==}, {==}}
    case Pm.Prim.word_xor{}:
      At{Nu.n58(), {==}, {==}}
    case Pm.Prim.word_shl_put{}:
      At{Nu.n59(), {==}, {==}}
    case Pm.Prim.word_shl{}:
      At{Nu.n60(), {==}, {==}}
    case Pm.Prim.word_shr_pad{}:
      At{Nu.n61(), {==}, {==}}
    case Pm.Prim.word_shr{}:
      At{Nu.n62(), {==}, {==}}
    case Pm.Prim.word_cmp_fin{}:
      At{Nu.n63(), {==}, {==}}
    case Pm.Prim.word_inc{}:
      At{Nu.n64(), {==}, {==}}
    case Pm.Prim.word_adc{}:
      At{Nu.n65(), {==}, {==}}
    case Pm.Prim.word_add{}:
      At{Nu.n66(), {==}, {==}}
    case Pm.Prim.word_sub{}:
      At{Nu.n67(), {==}, {==}}
    case Pm.Prim.word_mul_go{}:
      At{Nu.n68(), {==}, {==}}
    case Pm.Prim.word_mul{}:
      At{Nu.n69(), {==}, {==}}
    case Pm.Prim.word_low{}:
      At{Nu.n70(), {==}, {==}}
    case Pm.Prim.word_pad{}:
      At{Nu.n71(), {==}, {==}}
    case Pm.Prim.u32_lit0{}:
      At{Nu.n72(), {==}, {==}}
    case Pm.Prim.word_shl_out_con{}:
      At{Nu.n73(), {==}, {==}}
    case Pm.Prim.word_shl_out{}:
      At{Nu.n74(), {==}, {==}}
    case Pm.Prim.u32_divmod_go_fin{}:
      At{Nu.n75(), {==}, {==}}
    case Pm.Prim.u32_divmod_go_shl{}:
      At{Nu.n76(), {==}, {==}}
    case Pm.Prim.u32_divmod_go_rec{}:
      At{Nu.n77(), {==}, {==}}
    case Pm.Prim.u32_divmod_go{}:
      At{Nu.n78(), {==}, {==}}
    case Pm.Prim.u32_div_fin{}:
      At{Nu.n79(), {==}, {==}}
    case Pm.Prim.u32_div_if{}:
      At{Nu.n80(), {==}, {==}}
    case Pm.Prim.u32_div{}:
      At{Nu.n81(), {==}, {==}}
    case Pm.Prim.u32_mod_fin{}:
      At{Nu.n82(), {==}, {==}}
    case Pm.Prim.u32_mod_if{}:
      At{Nu.n83(), {==}, {==}}
    case Pm.Prim.u32_mod{}:
      At{Nu.n84(), {==}, {==}}
    case Pm.Prim.nat_divmod_go{}:
      At{Nu.n85(), {==}, {==}}
    case Pm.Prim.nat_divmod{}:
      At{Nu.n86(), {==}, {==}}
    case Pm.Prim.u32_lit1{}:
      At{Nu.n87(), {==}, {==}}
    case Pm.Prim.u32_lit_5{}:
      At{Nu.n88(), {==}, {==}}
    case Pm.Prim.u32_lit_3{}:
      At{Nu.n89(), {==}, {==}}
    case Pm.Prim.u32_lit_f{}:
      At{Nu.n90(), {==}, {==}}
    case Pm.Prim.u32_lit_01{}:
      At{Nu.n91(), {==}, {==}}
    case Pm.Prim.bool_to_u32{}:
      At{Nu.n92(), {==}, {==}}
    case Pm.Prim.u32_log2_go{}:
      At{Nu.n93(), {==}, {==}}
    case Pm.Prim.u32_popcount{}:
      At{Nu.n94(), {==}, {==}}
    case Pm.Prim.u32_ctz{}:
      At{Nu.n95(), {==}, {==}}
    case Pm.Prim.u32_log2{}:
      At{Nu.n96(), {==}, {==}}
    case Pm.Prim.flt{f}:
      flt.at(f)

def at.nth(-p: Pm.Prim, a: At<p>) -> {nth(all(), Pm.Prim.id(p)) == p : Pm.Prim}:
  match a:
    case At{+n, +en, +e}:
      %en : {nth(all(), _) == p : Pm.Prim}
      e

def id.nth(p: Pm.Prim) -> {nth(all(), Pm.Prim.id(p)) == p : Pm.Prim}:
  at.nth(p, prim.at(p))

# primitives with the same number are the same
def id.inj(+p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.id(p) == Pm.Prim.id(q) : Nat}) -> {p == q : Pm.Prim}:
  %id.nth(p) : {_ == q : Pm.Prim}
  %Equal.sym(Nat, Pm.Prim.id(p), Pm.Prim.id(q), h) : {nth(all(), _) == q : Pm.Prim}
  id.nth(q)

def all.b(~P: @+x: Pm.Prim -> Bool, ps: List<&2, Pm.Prim>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      Bool.and(P(p), all.b(P, rest))

def nth.all(~P: @+x: Pm.Prim -> Bool, ps: List<&2, Pm.Prim>, n: Nat, h: {all.b(P, ps) == True{} : Bool}, h0: {P(Pm.Prim.nat_add{}) == True{} : Bool}) -> {P(nth(ps, n)) == True{} : Bool}:
  match ps n:
    case Nil{} _:
      h0
    case Con{+p, +rest} 0n:
      Kt.and.l(P(p), all.b(P, rest), h)
    case Con{+p, +rest} 1n+m:
      nth.all(P, rest, m, Kt.and.r(P(p), all.b(P, rest), h), h0)

def at.all(~P: @+x: Pm.Prim -> Bool, -p: Pm.Prim, a: At<p>, h: {all.b(P, all()) == True{} : Bool}, h0: {P(Pm.Prim.nat_add{}) == True{} : Bool}) -> {P(p) == True{} : Bool}:
  match a:
    case At{+n, _, +e}:
      %e : {P(_) == True{} : Bool}
      nth.all(P, all(), n, h, h0)

def prim.all(~P: @+x: Pm.Prim -> Bool, p: Pm.Prim, h: {all.b(P, all()) == True{} : Bool}, h0: {P(Pm.Prim.nat_add{}) == True{} : Bool}) -> {P(p) == True{} : Bool}:
  at.all(P, p, prim.at(p), h, h0)

def depths() -> List<&2, Nat>:
  [
    0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 0n, 2n, 1n, 5n, 5n, 7n, 2n, 2n,
    3n, 2n, 1n, 2n, 2n, 3n, 3n, 3n, 4n, 4n, 4n, 4n, 4n, 4n, 5n, 5n, 5n, 2n, 2n, 3n,
    1n, 2n, 0n, 0n, 0n, 1n, 0n, 2n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 2n, 0n,
    1n, 0n, 1n, 1n, 0n, 3n, 4n, 4n, 5n, 6n, 0n, 1n, 0n, 0n, 1n, 6n, 7n, 8n, 9n, 0n,
    10n, 11n, 0n, 10n, 11n, 0n, 1n, 0n, 0n, 0n, 0n, 0n, 1n, 5n, 8n, 9n, 6n, 0n, 0n, 1n,
    2n, 0n, 0n, 5n, 6n, 0n, 1n, 0n, 1n, 2n, 3n, 3n, 0n, 3n, 0n, 0n, 1n, 6n, 7n, 1n,
    1n, 4n, 6n, 7n, 8n, 1n, 2n, 3n, 0n, 9n, 10n, 0n, 0n, 1n, 6n, 11n, 12n, 2n, 5n, 6n,
    7n, 9n, 10n, 11n, 0n, 1n, 8n, 3n, 9n, 10n, 1n, 2n, 3n, 11n, 13n, 14n, 3n, 1n, 4n, 14n,
    15n, 7n, 8n, 0n, 9n, 13n, 14n, 4n, 5n, 6n, 7n, 8n, 9n, 10n, 11n, 13n, 14n, 4n, 5n, 6n,
    7n, 8n, 9n, 13n, 14n, 0n, 2n, 6n, 7n, 13n, 14n, 14n, 14n, 12n, 13n, 8n]

def nth.nat(ns: List<&2, Nat>, n: Nat) -> Nat:
  match ns n:
    case Nil{} _:
      0n
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+m:
      nth.nat(rest, m)

def depth(p: Pm.Prim) -> Nat:
  nth.nat(depths(), Pm.Prim.id(p))

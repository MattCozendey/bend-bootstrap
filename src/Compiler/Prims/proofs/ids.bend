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
      At{97n, {==}, {==}}
    case Pm.Flt.lit_2143289344{}:
      At{98n, {==}, {==}}
    case Pm.Flt.f32_nan{}:
      At{99n, {==}, {==}}
    case Pm.Flt.f32_canon_if{}:
      At{100n, {==}, {==}}
    case Pm.Flt.lit_2147483647{}:
      At{101n, {==}, {==}}
    case Pm.Flt.lit_2139095041{}:
      At{102n, {==}, {==}}
    case Pm.Flt.f32_canon{}:
      At{103n, {==}, {==}}
    case Pm.Flt.f32_out{}:
      At{104n, {==}, {==}}
    case Pm.Flt.sd_cat{}:
      At{105n, {==}, {==}}
    case Pm.Flt.pack_of{}:
      At{106n, {==}, {==}}
    case Pm.Flt.sd_high{}:
      At{107n, {==}, {==}}
    case Pm.Flt.sd_split{}:
      At{108n, {==}, {==}}
    case Pm.Flt.pack{}:
      At{109n, {==}, {==}}
    case Pm.Flt.inf{}:
      At{110n, {==}, {==}}
    case Pm.Flt.zero{}:
      At{111n, {==}, {==}}
    case Pm.Flt.round_if{}:
      At{112n, {==}, {==}}
    case Pm.Flt.sd_is_zero{}:
      At{113n, {==}, {==}}
    case Pm.Flt.lit_2{}:
      At{114n, {==}, {==}}
    case Pm.Flt.lit_65536{}:
      At{115n, {==}, {==}}
    case Pm.Flt.offset{}:
      At{116n, {==}, {==}}
    case Pm.Flt.bias{}:
      At{117n, {==}, {==}}
    case Pm.Flt.emin{}:
      At{118n, {==}, {==}}
    case Pm.Flt.sd_resize{}:
      At{119n, {==}, {==}}
    case Pm.Flt.dir_is_up{}:
      At{120n, {==}, {==}}
    case Pm.Flt.round_field{}:
      At{121n, {==}, {==}}
    case Pm.Flt.inf_field{}:
      At{122n, {==}, {==}}
    case Pm.Flt.round_bits{}:
      At{123n, {==}, {==}}
    case Pm.Flt.round_up{}:
      At{124n, {==}, {==}}
    case Pm.Flt.jam{}:
      At{125n, {==}, {==}}
    case Pm.Flt.shr_jam_step{}:
      At{126n, {==}, {==}}
    case Pm.Flt.shr_jam{}:
      At{127n, {==}, {==}}
    case Pm.Flt.lit_3{}:
      At{128n, {==}, {==}}
    case Pm.Flt.round_final{}:
      At{129n, {==}, {==}}
    case Pm.Flt.round_wide{}:
      At{130n, {==}, {==}}
    case Pm.Flt.normalize_if{}:
      At{131n, {==}, {==}}
    case Pm.Flt.sd_msb_go{}:
      At{132n, {==}, {==}}
    case Pm.Flt.sd_msb{}:
      At{133n, {==}, {==}}
    case Pm.Flt.normalize{}:
      At{134n, {==}, {==}}
    case Pm.Flt.round{}:
      At{135n, {==}, {==}}
    case Pm.Flt.class_round{}:
      At{136n, {==}, {==}}
    case Pm.Flt.real_resize{}:
      At{137n, {==}, {==}}
    case Pm.Flt.sum_diff{}:
      At{138n, {==}, {==}}
    case Pm.Flt.sum_signed{}:
      At{139n, {==}, {==}}
    case Pm.Flt.sum_align{}:
      At{140n, {==}, {==}}
    case Pm.Flt.sum_of{}:
      At{141n, {==}, {==}}
    case Pm.Flt.sum{}:
      At{142n, {==}, {==}}
    case Pm.Flt.add_class{}:
      At{143n, {==}, {==}}
    case Pm.Flt.sd_push{}:
      At{144n, {==}, {==}}
    case Pm.Flt.sd_top{}:
      At{145n, {==}, {==}}
    case Pm.Flt.classify_of{}:
      At{146n, {==}, {==}}
    case Pm.Flt.sd_is_ones{}:
      At{147n, {==}, {==}}
    case Pm.Flt.classify_mag{}:
      At{148n, {==}, {==}}
    case Pm.Flt.classify_sign{}:
      At{149n, {==}, {==}}
    case Pm.Flt.unpack_sign{}:
      At{150n, {==}, {==}}
    case Pm.Flt.unpack_of{}:
      At{151n, {==}, {==}}
    case Pm.Flt.unpack{}:
      At{152n, {==}, {==}}
    case Pm.Flt.classify{}:
      At{153n, {==}, {==}}
    case Pm.Flt.add{}:
      At{154n, {==}, {==}}
    case Pm.Flt.f32_add{}:
      At{155n, {==}, {==}}
    case Pm.Flt.with_sign{}:
      At{156n, {==}, {==}}
    case Pm.Flt.width{}:
      At{157n, {==}, {==}}
    case Pm.Flt.neg{}:
      At{158n, {==}, {==}}
    case Pm.Flt.sub{}:
      At{159n, {==}, {==}}
    case Pm.Flt.f32_sub{}:
      At{160n, {==}, {==}}
    case Pm.Flt.real_mul{}:
      At{161n, {==}, {==}}
    case Pm.Flt.mul_of{}:
      At{162n, {==}, {==}}
    case Pm.Flt.class_sign{}:
      At{163n, {==}, {==}}
    case Pm.Flt.mul_class{}:
      At{164n, {==}, {==}}
    case Pm.Flt.mul{}:
      At{165n, {==}, {==}}
    case Pm.Flt.f32_mul{}:
      At{166n, {==}, {==}}
    case Pm.Flt.real_div_of{}:
      At{167n, {==}, {==}}
    case Pm.Flt.sd_divmod_fin{}:
      At{168n, {==}, {==}}
    case Pm.Flt.sd_divmod_shl{}:
      At{169n, {==}, {==}}
    case Pm.Flt.sd_divmod_rec{}:
      At{170n, {==}, {==}}
    case Pm.Flt.sd_divmod{}:
      At{171n, {==}, {==}}
    case Pm.Flt.real_div{}:
      At{172n, {==}, {==}}
    case Pm.Flt.div_of{}:
      At{173n, {==}, {==}}
    case Pm.Flt.div_class{}:
      At{174n, {==}, {==}}
    case Pm.Flt.div{}:
      At{175n, {==}, {==}}
    case Pm.Flt.f32_div{}:
      At{176n, {==}, {==}}
    case Pm.Flt.real_sqrt_of{}:
      At{177n, {==}, {==}}
    case Pm.Flt.isqrt_step{}:
      At{178n, {==}, {==}}
    case Pm.Flt.isqrt{}:
      At{179n, {==}, {==}}
    case Pm.Flt.real_sqrt{}:
      At{180n, {==}, {==}}
    case Pm.Flt.sqrt_num{}:
      At{181n, {==}, {==}}
    case Pm.Flt.sqrt_class{}:
      At{182n, {==}, {==}}
    case Pm.Flt.sqrt{}:
      At{183n, {==}, {==}}
    case Pm.Flt.f32_sqrt{}:
      At{184n, {==}, {==}}
    case Pm.Flt.lsb{}:
      At{185n, {==}, {==}}
    case Pm.Flt.real_integral_of{}:
      At{186n, {==}, {==}}
    case Pm.Flt.real_integral{}:
      At{187n, {==}, {==}}
    case Pm.Flt.integral_class{}:
      At{188n, {==}, {==}}
    case Pm.Flt.integral{}:
      At{189n, {==}, {==}}
    case Pm.Flt.f32_floor{}:
      At{190n, {==}, {==}}
    case Pm.Flt.f32_ceil{}:
      At{191n, {==}, {==}}
    case Pm.Flt.f32_trunc{}:
      At{192n, {==}, {==}}
    case Pm.Flt.convert_u{}:
      At{193n, {==}, {==}}
    case Pm.Flt.f32_convert{}:
      At{194n, {==}, {==}}
    case Pm.Flt.sum_order{}:
      At{195n, {==}, {==}}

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
      At{16n, {==}, {==}}
    case Pm.Prim.u32_mul{}:
      At{17n, {==}, {==}}
    case Pm.Prim.u32_and{}:
      At{18n, {==}, {==}}
    case Pm.Prim.u32_or{}:
      At{19n, {==}, {==}}
    case Pm.Prim.u32_xor{}:
      At{20n, {==}, {==}}
    case Pm.Prim.u32_not{}:
      At{21n, {==}, {==}}
    case Pm.Prim.u32_inc{}:
      At{22n, {==}, {==}}
    case Pm.Prim.u32_shl{}:
      At{23n, {==}, {==}}
    case Pm.Prim.u32_shr{}:
      At{24n, {==}, {==}}
    case Pm.Prim.u32_shln{}:
      At{25n, {==}, {==}}
    case Pm.Prim.u32_shrn{}:
      At{26n, {==}, {==}}
    case Pm.Prim.u32_cmp{}:
      At{27n, {==}, {==}}
    case Pm.Prim.u32_is_eq{}:
      At{28n, {==}, {==}}
    case Pm.Prim.u32_is_ne{}:
      At{29n, {==}, {==}}
    case Pm.Prim.u32_is_lt{}:
      At{30n, {==}, {==}}
    case Pm.Prim.u32_is_le{}:
      At{31n, {==}, {==}}
    case Pm.Prim.u32_is_gt{}:
      At{32n, {==}, {==}}
    case Pm.Prim.u32_is_ge{}:
      At{33n, {==}, {==}}
    case Pm.Prim.u32_is_zero{}:
      At{34n, {==}, {==}}
    case Pm.Prim.u32_min{}:
      At{35n, {==}, {==}}
    case Pm.Prim.u32_max{}:
      At{36n, {==}, {==}}
    case Pm.Prim.u32_to_nat{}:
      At{37n, {==}, {==}}
    case Pm.Prim.u32_from_nat{}:
      At{38n, {==}, {==}}
    case Pm.Prim.byte_is_eq{}:
      At{39n, {==}, {==}}
    case Pm.Prim.byte_from_u32{}:
      At{40n, {==}, {==}}
    case Pm.Prim.byte_to_u32{}:
      At{41n, {==}, {==}}
    case Pm.Prim.bool_not{}:
      At{42n, {==}, {==}}
    case Pm.Prim.bool_and{}:
      At{43n, {==}, {==}}
    case Pm.Prim.bool_or{}:
      At{44n, {==}, {==}}
    case Pm.Prim.bool_xor{}:
      At{45n, {==}, {==}}
    case Pm.Prim.bool_cmp{}:
      At{46n, {==}, {==}}
    case Pm.Prim.bool_full_add{}:
      At{47n, {==}, {==}}
    case Pm.Prim.bool_pick{}:
      At{48n, {==}, {==}}
    case Pm.Prim.cmp_is_eq{}:
      At{49n, {==}, {==}}
    case Pm.Prim.cmp_is_lt{}:
      At{50n, {==}, {==}}
    case Pm.Prim.cmp_is_le{}:
      At{51n, {==}, {==}}
    case Pm.Prim.cmp_is_gt{}:
      At{52n, {==}, {==}}
    case Pm.Prim.cmp_is_ge{}:
      At{53n, {==}, {==}}
    case Pm.Prim.word_zero{}:
      At{54n, {==}, {==}}
    case Pm.Prim.word_not{}:
      At{55n, {==}, {==}}
    case Pm.Prim.word_and{}:
      At{56n, {==}, {==}}
    case Pm.Prim.word_or{}:
      At{57n, {==}, {==}}
    case Pm.Prim.word_xor{}:
      At{58n, {==}, {==}}
    case Pm.Prim.word_shl_put{}:
      At{59n, {==}, {==}}
    case Pm.Prim.word_shl{}:
      At{60n, {==}, {==}}
    case Pm.Prim.word_shr_pad{}:
      At{61n, {==}, {==}}
    case Pm.Prim.word_shr{}:
      At{62n, {==}, {==}}
    case Pm.Prim.word_cmp_fin{}:
      At{63n, {==}, {==}}
    case Pm.Prim.word_inc{}:
      At{64n, {==}, {==}}
    case Pm.Prim.word_adc{}:
      At{65n, {==}, {==}}
    case Pm.Prim.word_add{}:
      At{66n, {==}, {==}}
    case Pm.Prim.word_sub{}:
      At{67n, {==}, {==}}
    case Pm.Prim.word_mul_go{}:
      At{68n, {==}, {==}}
    case Pm.Prim.word_mul{}:
      At{69n, {==}, {==}}
    case Pm.Prim.word_low{}:
      At{70n, {==}, {==}}
    case Pm.Prim.word_pad{}:
      At{71n, {==}, {==}}
    case Pm.Prim.u32_lit0{}:
      At{72n, {==}, {==}}
    case Pm.Prim.word_shl_out_con{}:
      At{73n, {==}, {==}}
    case Pm.Prim.word_shl_out{}:
      At{74n, {==}, {==}}
    case Pm.Prim.u32_divmod_go_fin{}:
      At{75n, {==}, {==}}
    case Pm.Prim.u32_divmod_go_shl{}:
      At{76n, {==}, {==}}
    case Pm.Prim.u32_divmod_go_rec{}:
      At{77n, {==}, {==}}
    case Pm.Prim.u32_divmod_go{}:
      At{78n, {==}, {==}}
    case Pm.Prim.u32_div_fin{}:
      At{79n, {==}, {==}}
    case Pm.Prim.u32_div_if{}:
      At{80n, {==}, {==}}
    case Pm.Prim.u32_div{}:
      At{81n, {==}, {==}}
    case Pm.Prim.u32_mod_fin{}:
      At{82n, {==}, {==}}
    case Pm.Prim.u32_mod_if{}:
      At{83n, {==}, {==}}
    case Pm.Prim.u32_mod{}:
      At{84n, {==}, {==}}
    case Pm.Prim.nat_divmod_go{}:
      At{85n, {==}, {==}}
    case Pm.Prim.nat_divmod{}:
      At{86n, {==}, {==}}
    case Pm.Prim.u32_lit1{}:
      At{87n, {==}, {==}}
    case Pm.Prim.u32_lit_5{}:
      At{88n, {==}, {==}}
    case Pm.Prim.u32_lit_3{}:
      At{89n, {==}, {==}}
    case Pm.Prim.u32_lit_f{}:
      At{90n, {==}, {==}}
    case Pm.Prim.u32_lit_01{}:
      At{91n, {==}, {==}}
    case Pm.Prim.bool_to_u32{}:
      At{92n, {==}, {==}}
    case Pm.Prim.u32_log2_go{}:
      At{93n, {==}, {==}}
    case Pm.Prim.u32_popcount{}:
      At{94n, {==}, {==}}
    case Pm.Prim.u32_ctz{}:
      At{95n, {==}, {==}}
    case Pm.Prim.u32_log2{}:
      At{96n, {==}, {==}}
    case Pm.Prim.flt{f}:
      flt.at(f)

def at.nth(-p: Pm.Prim, a: At<p>) -> {nth(all(), Pm.Prim.id(p)) == p : Pm.Prim}:
  match a:
    case At{+n, +en, +e}:
      %en : {nth(all(), _) == p : Pm.Prim}
      e

def flt.nth(f: Pm.Flt) -> {nth(all(), Pm.Prim.id(Pm.Prim.flt{f})) == Pm.Prim.flt{f} : Pm.Prim}:
  at.nth(Pm.Prim.flt{f}, flt.at(f))

def id.nth(p: Pm.Prim) -> {nth(all(), Pm.Prim.id(p)) == p : Pm.Prim}:
  at.nth(p, prim.at(p))

# primitives with the same number are the same
def id.inj(+p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.id(p) == Pm.Prim.id(q) : Nat}) -> {p == q : Pm.Prim}:
  %id.nth(p) : {_ == q : Pm.Prim}
  %Equal.sym(Nat, Pm.Prim.id(p), Pm.Prim.id(q), h) : {nth(all(), _) == q : Pm.Prim}
  id.nth(q)

def and.l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          h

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
      and.l(P(p), all.b(P, rest), h)
    case Con{+p, +rest} 1n+m:
      nth.all(P, rest, m, and.r(P(p), all.b(P, rest), h), h0)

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

# how deep the calls of the defs that p calls go
def flt.depth(f: Pm.Flt) -> Nat:
  nth.nat(depths(), Pm.Prim.id(Pm.Prim.flt{f}))

def depth(p: Pm.Prim) -> Nat:
  nth.nat(depths(), Pm.Prim.id(p))

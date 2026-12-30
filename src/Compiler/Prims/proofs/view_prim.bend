# Prims proofs: structural views for Prims.Prim
# =============================================
#
# Partitions the 98 constructors of Pm.Prim into:
# - flt (1 ctor, carries Pm.Flt)
# - FormPrim (16 ctors with Fc.Shape.of / Fc.Arith.form)
# - ArithPrim (48 ctors with direct Fc.Arith.of)
# - Other (33 helper ctors with Fc.Arith.of = None{})

import Base
import ../impl.bend as Pm
import ../../../Shared/proofs/view_pick.bend as P

type FormPrim is Data:
  FP.word_not{}
  FP.word_and{}
  FP.word_or{}
  FP.word_xor{}
  FP.word_shl{}
  FP.word_shr{}
  FP.word_inc{}
  FP.word_adc{}
  FP.word_add{}
  FP.word_sub{}
  FP.word_mul_go{}
  FP.word_mul{}
  FP.word_low{}
  FP.word_pad{}
  FP.u32_divmod_go{}
  FP.nat_divmod_go{}

def form.prim(q: FormPrim) -> Pm.Prim:
  match q:
    case FP.word_not{}: Pm.Prim.word_not{}
    case FP.word_and{}: Pm.Prim.word_and{}
    case FP.word_or{}: Pm.Prim.word_or{}
    case FP.word_xor{}: Pm.Prim.word_xor{}
    case FP.word_shl{}: Pm.Prim.word_shl{}
    case FP.word_shr{}: Pm.Prim.word_shr{}
    case FP.word_inc{}: Pm.Prim.word_inc{}
    case FP.word_adc{}: Pm.Prim.word_adc{}
    case FP.word_add{}: Pm.Prim.word_add{}
    case FP.word_sub{}: Pm.Prim.word_sub{}
    case FP.word_mul_go{}: Pm.Prim.word_mul_go{}
    case FP.word_mul{}: Pm.Prim.word_mul{}
    case FP.word_low{}: Pm.Prim.word_low{}
    case FP.word_pad{}: Pm.Prim.word_pad{}
    case FP.u32_divmod_go{}: Pm.Prim.u32_divmod_go{}
    case FP.nat_divmod_go{}: Pm.Prim.nat_divmod_go{}

type ArithPrim is Data:
  AP.nat_add{}
  AP.nat_sub{}
  AP.nat_mul{}
  AP.nat_double{}
  AP.nat_cmp{}
  AP.nat_is_eq{}
  AP.nat_is_ne{}
  AP.nat_is_lt{}
  AP.nat_is_le{}
  AP.nat_is_gt{}
  AP.nat_is_ge{}
  AP.nat_min{}
  AP.nat_max{}
  AP.word_cmp{}
  AP.word_to_nat{}
  AP.u32_add{}
  AP.u32_sub{}
  AP.u32_mul{}
  AP.u32_div{}
  AP.u32_mod{}
  AP.u32_and{}
  AP.u32_or{}
  AP.u32_xor{}
  AP.u32_not{}
  AP.u32_inc{}
  AP.u32_shl{}
  AP.u32_shr{}
  AP.u32_shln{}
  AP.u32_shrn{}
  AP.u32_cmp{}
  AP.u32_is_eq{}
  AP.u32_is_ne{}
  AP.u32_is_lt{}
  AP.u32_is_le{}
  AP.u32_is_gt{}
  AP.u32_is_ge{}
  AP.u32_is_zero{}
  AP.u32_min{}
  AP.u32_max{}
  AP.u32_to_nat{}
  AP.u32_popcount{}
  AP.u32_ctz{}
  AP.u32_log2{}
  AP.u32_from_nat{}
  AP.byte_is_eq{}
  AP.byte_from_u32{}
  AP.byte_to_u32{}
  AP.nat_divmod{}

def arith.prim(q: ArithPrim) -> Pm.Prim:
  match q:
    case AP.nat_add{}: Pm.Prim.nat_add{}
    case AP.nat_sub{}: Pm.Prim.nat_sub{}
    case AP.nat_mul{}: Pm.Prim.nat_mul{}
    case AP.nat_double{}: Pm.Prim.nat_double{}
    case AP.nat_cmp{}: Pm.Prim.nat_cmp{}
    case AP.nat_is_eq{}: Pm.Prim.nat_is_eq{}
    case AP.nat_is_ne{}: Pm.Prim.nat_is_ne{}
    case AP.nat_is_lt{}: Pm.Prim.nat_is_lt{}
    case AP.nat_is_le{}: Pm.Prim.nat_is_le{}
    case AP.nat_is_gt{}: Pm.Prim.nat_is_gt{}
    case AP.nat_is_ge{}: Pm.Prim.nat_is_ge{}
    case AP.nat_min{}: Pm.Prim.nat_min{}
    case AP.nat_max{}: Pm.Prim.nat_max{}
    case AP.word_cmp{}: Pm.Prim.word_cmp{}
    case AP.word_to_nat{}: Pm.Prim.word_to_nat{}
    case AP.u32_add{}: Pm.Prim.u32_add{}
    case AP.u32_sub{}: Pm.Prim.u32_sub{}
    case AP.u32_mul{}: Pm.Prim.u32_mul{}
    case AP.u32_div{}: Pm.Prim.u32_div{}
    case AP.u32_mod{}: Pm.Prim.u32_mod{}
    case AP.u32_and{}: Pm.Prim.u32_and{}
    case AP.u32_or{}: Pm.Prim.u32_or{}
    case AP.u32_xor{}: Pm.Prim.u32_xor{}
    case AP.u32_not{}: Pm.Prim.u32_not{}
    case AP.u32_inc{}: Pm.Prim.u32_inc{}
    case AP.u32_shl{}: Pm.Prim.u32_shl{}
    case AP.u32_shr{}: Pm.Prim.u32_shr{}
    case AP.u32_shln{}: Pm.Prim.u32_shln{}
    case AP.u32_shrn{}: Pm.Prim.u32_shrn{}
    case AP.u32_cmp{}: Pm.Prim.u32_cmp{}
    case AP.u32_is_eq{}: Pm.Prim.u32_is_eq{}
    case AP.u32_is_ne{}: Pm.Prim.u32_is_ne{}
    case AP.u32_is_lt{}: Pm.Prim.u32_is_lt{}
    case AP.u32_is_le{}: Pm.Prim.u32_is_le{}
    case AP.u32_is_gt{}: Pm.Prim.u32_is_gt{}
    case AP.u32_is_ge{}: Pm.Prim.u32_is_ge{}
    case AP.u32_is_zero{}: Pm.Prim.u32_is_zero{}
    case AP.u32_min{}: Pm.Prim.u32_min{}
    case AP.u32_max{}: Pm.Prim.u32_max{}
    case AP.u32_to_nat{}: Pm.Prim.u32_to_nat{}
    case AP.u32_popcount{}: Pm.Prim.u32_popcount{}
    case AP.u32_ctz{}: Pm.Prim.u32_ctz{}
    case AP.u32_log2{}: Pm.Prim.u32_log2{}
    case AP.u32_from_nat{}: Pm.Prim.u32_from_nat{}
    case AP.byte_is_eq{}: Pm.Prim.byte_is_eq{}
    case AP.byte_from_u32{}: Pm.Prim.byte_from_u32{}
    case AP.byte_to_u32{}: Pm.Prim.byte_to_u32{}
    case AP.nat_divmod{}: Pm.Prim.nat_divmod{}

def prim.sees(-R: Type, -d: Pm.Prim -> R) -> Pm.Prim -> R -> Type:
  P.cases(Pm.Prim -> R -> Type,
    \{Pm.Prim.nat_add: P.Mark(R, d(Pm.Prim.nat_add{})); \{Pm.Prim.nat_sub: P.Mark(R, d(Pm.Prim.nat_sub{})); \{Pm.Prim.nat_mul: P.Mark(R, d(Pm.Prim.nat_mul{})); \{Pm.Prim.nat_double: P.Mark(R, d(Pm.Prim.nat_double{}));
    \{Pm.Prim.nat_cmp: P.Mark(R, d(Pm.Prim.nat_cmp{})); \{Pm.Prim.nat_is_eq: P.Mark(R, d(Pm.Prim.nat_is_eq{})); \{Pm.Prim.nat_is_ne: P.Mark(R, d(Pm.Prim.nat_is_ne{})); \{Pm.Prim.nat_is_lt: P.Mark(R, d(Pm.Prim.nat_is_lt{}));
    \{Pm.Prim.nat_is_le: P.Mark(R, d(Pm.Prim.nat_is_le{})); \{Pm.Prim.nat_is_gt: P.Mark(R, d(Pm.Prim.nat_is_gt{})); \{Pm.Prim.nat_is_ge: P.Mark(R, d(Pm.Prim.nat_is_ge{})); \{Pm.Prim.nat_min: P.Mark(R, d(Pm.Prim.nat_min{}));
    \{Pm.Prim.nat_max: P.Mark(R, d(Pm.Prim.nat_max{})); \{Pm.Prim.word_cmp: P.Mark(R, d(Pm.Prim.word_cmp{})); \{Pm.Prim.word_to_nat: P.Mark(R, d(Pm.Prim.word_to_nat{})); \{Pm.Prim.u32_add: P.Mark(R, d(Pm.Prim.u32_add{}));
    \{Pm.Prim.u32_sub: P.Mark(R, d(Pm.Prim.u32_sub{})); \{Pm.Prim.u32_mul: P.Mark(R, d(Pm.Prim.u32_mul{})); \{Pm.Prim.u32_and: P.Mark(R, d(Pm.Prim.u32_and{})); \{Pm.Prim.u32_or: P.Mark(R, d(Pm.Prim.u32_or{}));
    \{Pm.Prim.u32_xor: P.Mark(R, d(Pm.Prim.u32_xor{})); \{Pm.Prim.u32_not: P.Mark(R, d(Pm.Prim.u32_not{})); \{Pm.Prim.u32_inc: P.Mark(R, d(Pm.Prim.u32_inc{})); \{Pm.Prim.u32_shl: P.Mark(R, d(Pm.Prim.u32_shl{}));
    \{Pm.Prim.u32_shr: P.Mark(R, d(Pm.Prim.u32_shr{})); \{Pm.Prim.u32_shln: P.Mark(R, d(Pm.Prim.u32_shln{})); \{Pm.Prim.u32_shrn: P.Mark(R, d(Pm.Prim.u32_shrn{})); \{Pm.Prim.u32_cmp: P.Mark(R, d(Pm.Prim.u32_cmp{}));
    \{Pm.Prim.u32_is_eq: P.Mark(R, d(Pm.Prim.u32_is_eq{})); \{Pm.Prim.u32_is_ne: P.Mark(R, d(Pm.Prim.u32_is_ne{})); \{Pm.Prim.u32_is_lt: P.Mark(R, d(Pm.Prim.u32_is_lt{})); \{Pm.Prim.u32_is_le: P.Mark(R, d(Pm.Prim.u32_is_le{}));
    \{Pm.Prim.u32_is_gt: P.Mark(R, d(Pm.Prim.u32_is_gt{})); \{Pm.Prim.u32_is_ge: P.Mark(R, d(Pm.Prim.u32_is_ge{})); \{Pm.Prim.u32_is_zero: P.Mark(R, d(Pm.Prim.u32_is_zero{})); \{Pm.Prim.u32_min: P.Mark(R, d(Pm.Prim.u32_min{}));
    \{Pm.Prim.u32_max: P.Mark(R, d(Pm.Prim.u32_max{})); \{Pm.Prim.u32_to_nat: P.Mark(R, d(Pm.Prim.u32_to_nat{})); \{Pm.Prim.u32_from_nat: P.Mark(R, d(Pm.Prim.u32_from_nat{})); \{Pm.Prim.byte_is_eq: P.Mark(R, d(Pm.Prim.byte_is_eq{}));
    \{Pm.Prim.byte_from_u32: P.Mark(R, d(Pm.Prim.byte_from_u32{})); \{Pm.Prim.byte_to_u32: P.Mark(R, d(Pm.Prim.byte_to_u32{})); \{Pm.Prim.bool_not: P.Mark(R, d(Pm.Prim.bool_not{})); \{Pm.Prim.bool_and: P.Mark(R, d(Pm.Prim.bool_and{}));
    \{Pm.Prim.bool_or: P.Mark(R, d(Pm.Prim.bool_or{})); \{Pm.Prim.bool_xor: P.Mark(R, d(Pm.Prim.bool_xor{})); \{Pm.Prim.bool_cmp: P.Mark(R, d(Pm.Prim.bool_cmp{})); \{Pm.Prim.bool_full_add: P.Mark(R, d(Pm.Prim.bool_full_add{}));
    \{Pm.Prim.bool_pick: P.Mark(R, d(Pm.Prim.bool_pick{})); \{Pm.Prim.cmp_is_eq: P.Mark(R, d(Pm.Prim.cmp_is_eq{})); \{Pm.Prim.cmp_is_lt: P.Mark(R, d(Pm.Prim.cmp_is_lt{})); \{Pm.Prim.cmp_is_le: P.Mark(R, d(Pm.Prim.cmp_is_le{}));
    \{Pm.Prim.cmp_is_gt: P.Mark(R, d(Pm.Prim.cmp_is_gt{})); \{Pm.Prim.cmp_is_ge: P.Mark(R, d(Pm.Prim.cmp_is_ge{})); \{Pm.Prim.word_zero: P.Mark(R, d(Pm.Prim.word_zero{})); \{Pm.Prim.word_not: P.Mark(R, d(Pm.Prim.word_not{}));
    \{Pm.Prim.word_and: P.Mark(R, d(Pm.Prim.word_and{})); \{Pm.Prim.word_or: P.Mark(R, d(Pm.Prim.word_or{})); \{Pm.Prim.word_xor: P.Mark(R, d(Pm.Prim.word_xor{})); \{Pm.Prim.word_shl_put: P.Mark(R, d(Pm.Prim.word_shl_put{}));
    \{Pm.Prim.word_shl: P.Mark(R, d(Pm.Prim.word_shl{})); \{Pm.Prim.word_shr_pad: P.Mark(R, d(Pm.Prim.word_shr_pad{})); \{Pm.Prim.word_shr: P.Mark(R, d(Pm.Prim.word_shr{})); \{Pm.Prim.word_cmp_fin: P.Mark(R, d(Pm.Prim.word_cmp_fin{}));
    \{Pm.Prim.word_inc: P.Mark(R, d(Pm.Prim.word_inc{})); \{Pm.Prim.word_adc: P.Mark(R, d(Pm.Prim.word_adc{})); \{Pm.Prim.word_add: P.Mark(R, d(Pm.Prim.word_add{})); \{Pm.Prim.word_sub: P.Mark(R, d(Pm.Prim.word_sub{}));
    \{Pm.Prim.word_mul_go: P.Mark(R, d(Pm.Prim.word_mul_go{})); \{Pm.Prim.word_mul: P.Mark(R, d(Pm.Prim.word_mul{})); \{Pm.Prim.word_low: P.Mark(R, d(Pm.Prim.word_low{})); \{Pm.Prim.word_pad: P.Mark(R, d(Pm.Prim.word_pad{}));
    \{Pm.Prim.u32_lit0: P.Mark(R, d(Pm.Prim.u32_lit0{})); \{Pm.Prim.word_shl_out_con: P.Mark(R, d(Pm.Prim.word_shl_out_con{})); \{Pm.Prim.word_shl_out: P.Mark(R, d(Pm.Prim.word_shl_out{})); \{Pm.Prim.u32_divmod_go_fin: P.Mark(R, d(Pm.Prim.u32_divmod_go_fin{}));
    \{Pm.Prim.u32_divmod_go_shl: P.Mark(R, d(Pm.Prim.u32_divmod_go_shl{})); \{Pm.Prim.u32_divmod_go_rec: P.Mark(R, d(Pm.Prim.u32_divmod_go_rec{})); \{Pm.Prim.u32_divmod_go: P.Mark(R, d(Pm.Prim.u32_divmod_go{})); \{Pm.Prim.u32_div_fin: P.Mark(R, d(Pm.Prim.u32_div_fin{}));
    \{Pm.Prim.u32_div_if: P.Mark(R, d(Pm.Prim.u32_div_if{})); \{Pm.Prim.u32_div: P.Mark(R, d(Pm.Prim.u32_div{})); \{Pm.Prim.u32_mod_fin: P.Mark(R, d(Pm.Prim.u32_mod_fin{})); \{Pm.Prim.u32_mod_if: P.Mark(R, d(Pm.Prim.u32_mod_if{}));
    \{Pm.Prim.u32_mod: P.Mark(R, d(Pm.Prim.u32_mod{})); \{Pm.Prim.nat_divmod_go: P.Mark(R, d(Pm.Prim.nat_divmod_go{})); \{Pm.Prim.nat_divmod: P.Mark(R, d(Pm.Prim.nat_divmod{})); \{Pm.Prim.u32_lit1: P.Mark(R, d(Pm.Prim.u32_lit1{}));
    \{Pm.Prim.u32_lit_5: P.Mark(R, d(Pm.Prim.u32_lit_5{})); \{Pm.Prim.u32_lit_3: P.Mark(R, d(Pm.Prim.u32_lit_3{})); \{Pm.Prim.u32_lit_f: P.Mark(R, d(Pm.Prim.u32_lit_f{})); \{Pm.Prim.u32_lit_01: P.Mark(R, d(Pm.Prim.u32_lit_01{}));
    \{Pm.Prim.bool_to_u32: P.Mark(R, d(Pm.Prim.bool_to_u32{})); \{Pm.Prim.u32_log2_go: P.Mark(R, d(Pm.Prim.u32_log2_go{})); \{Pm.Prim.u32_popcount: P.Mark(R, d(Pm.Prim.u32_popcount{})); \{Pm.Prim.u32_ctz: P.Mark(R, d(Pm.Prim.u32_ctz{}));
    \{Pm.Prim.u32_log2: P.Mark(R, d(Pm.Prim.u32_log2{})); \{Pm.Prim.flt: x => P.Mark(R, d(Pm.Prim.flt{x})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def prim.def_f(-R: Type, d: Pm.Prim -> R) -> Pm.Prim -> R:
  \{Pm.Prim.nat_add: d(Pm.Prim.nat_add{}); \{Pm.Prim.nat_sub: d(Pm.Prim.nat_sub{}); \{Pm.Prim.nat_mul: d(Pm.Prim.nat_mul{}); \{Pm.Prim.nat_double: d(Pm.Prim.nat_double{});
  \{Pm.Prim.nat_cmp: d(Pm.Prim.nat_cmp{}); \{Pm.Prim.nat_is_eq: d(Pm.Prim.nat_is_eq{}); \{Pm.Prim.nat_is_ne: d(Pm.Prim.nat_is_ne{}); \{Pm.Prim.nat_is_lt: d(Pm.Prim.nat_is_lt{});
  \{Pm.Prim.nat_is_le: d(Pm.Prim.nat_is_le{}); \{Pm.Prim.nat_is_gt: d(Pm.Prim.nat_is_gt{}); \{Pm.Prim.nat_is_ge: d(Pm.Prim.nat_is_ge{}); \{Pm.Prim.nat_min: d(Pm.Prim.nat_min{});
  \{Pm.Prim.nat_max: d(Pm.Prim.nat_max{}); \{Pm.Prim.word_cmp: d(Pm.Prim.word_cmp{}); \{Pm.Prim.word_to_nat: d(Pm.Prim.word_to_nat{}); \{Pm.Prim.u32_add: d(Pm.Prim.u32_add{});
  \{Pm.Prim.u32_sub: d(Pm.Prim.u32_sub{}); \{Pm.Prim.u32_mul: d(Pm.Prim.u32_mul{}); \{Pm.Prim.u32_and: d(Pm.Prim.u32_and{}); \{Pm.Prim.u32_or: d(Pm.Prim.u32_or{});
  \{Pm.Prim.u32_xor: d(Pm.Prim.u32_xor{}); \{Pm.Prim.u32_not: d(Pm.Prim.u32_not{}); \{Pm.Prim.u32_inc: d(Pm.Prim.u32_inc{}); \{Pm.Prim.u32_shl: d(Pm.Prim.u32_shl{});
  \{Pm.Prim.u32_shr: d(Pm.Prim.u32_shr{}); \{Pm.Prim.u32_shln: d(Pm.Prim.u32_shln{}); \{Pm.Prim.u32_shrn: d(Pm.Prim.u32_shrn{}); \{Pm.Prim.u32_cmp: d(Pm.Prim.u32_cmp{});
  \{Pm.Prim.u32_is_eq: d(Pm.Prim.u32_is_eq{}); \{Pm.Prim.u32_is_ne: d(Pm.Prim.u32_is_ne{}); \{Pm.Prim.u32_is_lt: d(Pm.Prim.u32_is_lt{}); \{Pm.Prim.u32_is_le: d(Pm.Prim.u32_is_le{});
  \{Pm.Prim.u32_is_gt: d(Pm.Prim.u32_is_gt{}); \{Pm.Prim.u32_is_ge: d(Pm.Prim.u32_is_ge{}); \{Pm.Prim.u32_is_zero: d(Pm.Prim.u32_is_zero{}); \{Pm.Prim.u32_min: d(Pm.Prim.u32_min{});
  \{Pm.Prim.u32_max: d(Pm.Prim.u32_max{}); \{Pm.Prim.u32_to_nat: d(Pm.Prim.u32_to_nat{}); \{Pm.Prim.u32_from_nat: d(Pm.Prim.u32_from_nat{}); \{Pm.Prim.byte_is_eq: d(Pm.Prim.byte_is_eq{});
  \{Pm.Prim.byte_from_u32: d(Pm.Prim.byte_from_u32{}); \{Pm.Prim.byte_to_u32: d(Pm.Prim.byte_to_u32{}); \{Pm.Prim.bool_not: d(Pm.Prim.bool_not{}); \{Pm.Prim.bool_and: d(Pm.Prim.bool_and{});
  \{Pm.Prim.bool_or: d(Pm.Prim.bool_or{}); \{Pm.Prim.bool_xor: d(Pm.Prim.bool_xor{}); \{Pm.Prim.bool_cmp: d(Pm.Prim.bool_cmp{}); \{Pm.Prim.bool_full_add: d(Pm.Prim.bool_full_add{});
  \{Pm.Prim.bool_pick: d(Pm.Prim.bool_pick{}); \{Pm.Prim.cmp_is_eq: d(Pm.Prim.cmp_is_eq{}); \{Pm.Prim.cmp_is_lt: d(Pm.Prim.cmp_is_lt{}); \{Pm.Prim.cmp_is_le: d(Pm.Prim.cmp_is_le{});
  \{Pm.Prim.cmp_is_gt: d(Pm.Prim.cmp_is_gt{}); \{Pm.Prim.cmp_is_ge: d(Pm.Prim.cmp_is_ge{}); \{Pm.Prim.word_zero: d(Pm.Prim.word_zero{}); \{Pm.Prim.word_not: d(Pm.Prim.word_not{});
  \{Pm.Prim.word_and: d(Pm.Prim.word_and{}); \{Pm.Prim.word_or: d(Pm.Prim.word_or{}); \{Pm.Prim.word_xor: d(Pm.Prim.word_xor{}); \{Pm.Prim.word_shl_put: d(Pm.Prim.word_shl_put{});
  \{Pm.Prim.word_shl: d(Pm.Prim.word_shl{}); \{Pm.Prim.word_shr_pad: d(Pm.Prim.word_shr_pad{}); \{Pm.Prim.word_shr: d(Pm.Prim.word_shr{}); \{Pm.Prim.word_cmp_fin: d(Pm.Prim.word_cmp_fin{});
  \{Pm.Prim.word_inc: d(Pm.Prim.word_inc{}); \{Pm.Prim.word_adc: d(Pm.Prim.word_adc{}); \{Pm.Prim.word_add: d(Pm.Prim.word_add{}); \{Pm.Prim.word_sub: d(Pm.Prim.word_sub{});
  \{Pm.Prim.word_mul_go: d(Pm.Prim.word_mul_go{}); \{Pm.Prim.word_mul: d(Pm.Prim.word_mul{}); \{Pm.Prim.word_low: d(Pm.Prim.word_low{}); \{Pm.Prim.word_pad: d(Pm.Prim.word_pad{});
  \{Pm.Prim.u32_lit0: d(Pm.Prim.u32_lit0{}); \{Pm.Prim.word_shl_out_con: d(Pm.Prim.word_shl_out_con{}); \{Pm.Prim.word_shl_out: d(Pm.Prim.word_shl_out{}); \{Pm.Prim.u32_divmod_go_fin: d(Pm.Prim.u32_divmod_go_fin{});
  \{Pm.Prim.u32_divmod_go_shl: d(Pm.Prim.u32_divmod_go_shl{}); \{Pm.Prim.u32_divmod_go_rec: d(Pm.Prim.u32_divmod_go_rec{}); \{Pm.Prim.u32_divmod_go: d(Pm.Prim.u32_divmod_go{}); \{Pm.Prim.u32_div_fin: d(Pm.Prim.u32_div_fin{});
  \{Pm.Prim.u32_div_if: d(Pm.Prim.u32_div_if{}); \{Pm.Prim.u32_div: d(Pm.Prim.u32_div{}); \{Pm.Prim.u32_mod_fin: d(Pm.Prim.u32_mod_fin{}); \{Pm.Prim.u32_mod_if: d(Pm.Prim.u32_mod_if{});
  \{Pm.Prim.u32_mod: d(Pm.Prim.u32_mod{}); \{Pm.Prim.nat_divmod_go: d(Pm.Prim.nat_divmod_go{}); \{Pm.Prim.nat_divmod: d(Pm.Prim.nat_divmod{}); \{Pm.Prim.u32_lit1: d(Pm.Prim.u32_lit1{});
  \{Pm.Prim.u32_lit_5: d(Pm.Prim.u32_lit_5{}); \{Pm.Prim.u32_lit_3: d(Pm.Prim.u32_lit_3{}); \{Pm.Prim.u32_lit_f: d(Pm.Prim.u32_lit_f{}); \{Pm.Prim.u32_lit_01: d(Pm.Prim.u32_lit_01{});
  \{Pm.Prim.bool_to_u32: d(Pm.Prim.bool_to_u32{}); \{Pm.Prim.u32_log2_go: d(Pm.Prim.u32_log2_go{}); \{Pm.Prim.u32_popcount: d(Pm.Prim.u32_popcount{}); \{Pm.Prim.u32_ctz: d(Pm.Prim.u32_ctz{});
  \{Pm.Prim.u32_log2: d(Pm.Prim.u32_log2{}); \{Pm.Prim.flt: x => d(Pm.Prim.flt{x}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def prim.mask(+mf: Bool, +mfo: Bool, +ma: Bool, -R: Type, f: Pm.Prim -> R, d: Pm.Prim -> R) -> Pm.Prim -> R:
  \{Pm.Prim.nat_add: P.mask.f(ma, R, f(Pm.Prim.nat_add{}), d(Pm.Prim.nat_add{}));
  \{Pm.Prim.nat_sub: P.mask.f(ma, R, f(Pm.Prim.nat_sub{}), d(Pm.Prim.nat_sub{}));
  \{Pm.Prim.nat_mul: P.mask.f(ma, R, f(Pm.Prim.nat_mul{}), d(Pm.Prim.nat_mul{}));
  \{Pm.Prim.nat_double: P.mask.f(ma, R, f(Pm.Prim.nat_double{}), d(Pm.Prim.nat_double{}));
  \{Pm.Prim.nat_cmp: P.mask.f(ma, R, f(Pm.Prim.nat_cmp{}), d(Pm.Prim.nat_cmp{}));
  \{Pm.Prim.nat_is_eq: P.mask.f(ma, R, f(Pm.Prim.nat_is_eq{}), d(Pm.Prim.nat_is_eq{}));
  \{Pm.Prim.nat_is_ne: P.mask.f(ma, R, f(Pm.Prim.nat_is_ne{}), d(Pm.Prim.nat_is_ne{}));
  \{Pm.Prim.nat_is_lt: P.mask.f(ma, R, f(Pm.Prim.nat_is_lt{}), d(Pm.Prim.nat_is_lt{}));
  \{Pm.Prim.nat_is_le: P.mask.f(ma, R, f(Pm.Prim.nat_is_le{}), d(Pm.Prim.nat_is_le{}));
  \{Pm.Prim.nat_is_gt: P.mask.f(ma, R, f(Pm.Prim.nat_is_gt{}), d(Pm.Prim.nat_is_gt{}));
  \{Pm.Prim.nat_is_ge: P.mask.f(ma, R, f(Pm.Prim.nat_is_ge{}), d(Pm.Prim.nat_is_ge{}));
  \{Pm.Prim.nat_min: P.mask.f(ma, R, f(Pm.Prim.nat_min{}), d(Pm.Prim.nat_min{}));
  \{Pm.Prim.nat_max: P.mask.f(ma, R, f(Pm.Prim.nat_max{}), d(Pm.Prim.nat_max{}));
  \{Pm.Prim.word_cmp: P.mask.f(ma, R, f(Pm.Prim.word_cmp{}), d(Pm.Prim.word_cmp{}));
  \{Pm.Prim.word_to_nat: P.mask.f(ma, R, f(Pm.Prim.word_to_nat{}), d(Pm.Prim.word_to_nat{}));
  \{Pm.Prim.u32_add: P.mask.f(ma, R, f(Pm.Prim.u32_add{}), d(Pm.Prim.u32_add{}));
  \{Pm.Prim.u32_sub: P.mask.f(ma, R, f(Pm.Prim.u32_sub{}), d(Pm.Prim.u32_sub{}));
  \{Pm.Prim.u32_mul: P.mask.f(ma, R, f(Pm.Prim.u32_mul{}), d(Pm.Prim.u32_mul{}));
  \{Pm.Prim.u32_and: P.mask.f(ma, R, f(Pm.Prim.u32_and{}), d(Pm.Prim.u32_and{}));
  \{Pm.Prim.u32_or: P.mask.f(ma, R, f(Pm.Prim.u32_or{}), d(Pm.Prim.u32_or{}));
  \{Pm.Prim.u32_xor: P.mask.f(ma, R, f(Pm.Prim.u32_xor{}), d(Pm.Prim.u32_xor{}));
  \{Pm.Prim.u32_not: P.mask.f(ma, R, f(Pm.Prim.u32_not{}), d(Pm.Prim.u32_not{}));
  \{Pm.Prim.u32_inc: P.mask.f(ma, R, f(Pm.Prim.u32_inc{}), d(Pm.Prim.u32_inc{}));
  \{Pm.Prim.u32_shl: P.mask.f(ma, R, f(Pm.Prim.u32_shl{}), d(Pm.Prim.u32_shl{}));
  \{Pm.Prim.u32_shr: P.mask.f(ma, R, f(Pm.Prim.u32_shr{}), d(Pm.Prim.u32_shr{}));
  \{Pm.Prim.u32_shln: P.mask.f(ma, R, f(Pm.Prim.u32_shln{}), d(Pm.Prim.u32_shln{}));
  \{Pm.Prim.u32_shrn: P.mask.f(ma, R, f(Pm.Prim.u32_shrn{}), d(Pm.Prim.u32_shrn{}));
  \{Pm.Prim.u32_cmp: P.mask.f(ma, R, f(Pm.Prim.u32_cmp{}), d(Pm.Prim.u32_cmp{}));
  \{Pm.Prim.u32_is_eq: P.mask.f(ma, R, f(Pm.Prim.u32_is_eq{}), d(Pm.Prim.u32_is_eq{}));
  \{Pm.Prim.u32_is_ne: P.mask.f(ma, R, f(Pm.Prim.u32_is_ne{}), d(Pm.Prim.u32_is_ne{}));
  \{Pm.Prim.u32_is_lt: P.mask.f(ma, R, f(Pm.Prim.u32_is_lt{}), d(Pm.Prim.u32_is_lt{}));
  \{Pm.Prim.u32_is_le: P.mask.f(ma, R, f(Pm.Prim.u32_is_le{}), d(Pm.Prim.u32_is_le{}));
  \{Pm.Prim.u32_is_gt: P.mask.f(ma, R, f(Pm.Prim.u32_is_gt{}), d(Pm.Prim.u32_is_gt{}));
  \{Pm.Prim.u32_is_ge: P.mask.f(ma, R, f(Pm.Prim.u32_is_ge{}), d(Pm.Prim.u32_is_ge{}));
  \{Pm.Prim.u32_is_zero: P.mask.f(ma, R, f(Pm.Prim.u32_is_zero{}), d(Pm.Prim.u32_is_zero{}));
  \{Pm.Prim.u32_min: P.mask.f(ma, R, f(Pm.Prim.u32_min{}), d(Pm.Prim.u32_min{}));
  \{Pm.Prim.u32_max: P.mask.f(ma, R, f(Pm.Prim.u32_max{}), d(Pm.Prim.u32_max{}));
  \{Pm.Prim.u32_to_nat: P.mask.f(ma, R, f(Pm.Prim.u32_to_nat{}), d(Pm.Prim.u32_to_nat{}));
  \{Pm.Prim.u32_from_nat: P.mask.f(ma, R, f(Pm.Prim.u32_from_nat{}), d(Pm.Prim.u32_from_nat{}));
  \{Pm.Prim.byte_is_eq: P.mask.f(ma, R, f(Pm.Prim.byte_is_eq{}), d(Pm.Prim.byte_is_eq{}));
  \{Pm.Prim.byte_from_u32: P.mask.f(ma, R, f(Pm.Prim.byte_from_u32{}), d(Pm.Prim.byte_from_u32{}));
  \{Pm.Prim.byte_to_u32: P.mask.f(ma, R, f(Pm.Prim.byte_to_u32{}), d(Pm.Prim.byte_to_u32{}));
  \{Pm.Prim.bool_not: f(Pm.Prim.bool_not{}); \{Pm.Prim.bool_and: f(Pm.Prim.bool_and{}); \{Pm.Prim.bool_or: f(Pm.Prim.bool_or{}); \{Pm.Prim.bool_xor: f(Pm.Prim.bool_xor{});
  \{Pm.Prim.bool_cmp: f(Pm.Prim.bool_cmp{}); \{Pm.Prim.bool_full_add: f(Pm.Prim.bool_full_add{}); \{Pm.Prim.bool_pick: f(Pm.Prim.bool_pick{}); \{Pm.Prim.cmp_is_eq: f(Pm.Prim.cmp_is_eq{});
  \{Pm.Prim.cmp_is_lt: f(Pm.Prim.cmp_is_lt{}); \{Pm.Prim.cmp_is_le: f(Pm.Prim.cmp_is_le{}); \{Pm.Prim.cmp_is_gt: f(Pm.Prim.cmp_is_gt{}); \{Pm.Prim.cmp_is_ge: f(Pm.Prim.cmp_is_ge{});
  \{Pm.Prim.word_zero: f(Pm.Prim.word_zero{});
  \{Pm.Prim.word_not: P.mask.f(mfo, R, f(Pm.Prim.word_not{}), d(Pm.Prim.word_not{}));
  \{Pm.Prim.word_and: P.mask.f(mfo, R, f(Pm.Prim.word_and{}), d(Pm.Prim.word_and{}));
  \{Pm.Prim.word_or: P.mask.f(mfo, R, f(Pm.Prim.word_or{}), d(Pm.Prim.word_or{}));
  \{Pm.Prim.word_xor: P.mask.f(mfo, R, f(Pm.Prim.word_xor{}), d(Pm.Prim.word_xor{}));
  \{Pm.Prim.word_shl_put: f(Pm.Prim.word_shl_put{});
  \{Pm.Prim.word_shl: P.mask.f(mfo, R, f(Pm.Prim.word_shl{}), d(Pm.Prim.word_shl{}));
  \{Pm.Prim.word_shr_pad: f(Pm.Prim.word_shr_pad{});
  \{Pm.Prim.word_shr: P.mask.f(mfo, R, f(Pm.Prim.word_shr{}), d(Pm.Prim.word_shr{}));
  \{Pm.Prim.word_cmp_fin: f(Pm.Prim.word_cmp_fin{});
  \{Pm.Prim.word_inc: P.mask.f(mfo, R, f(Pm.Prim.word_inc{}), d(Pm.Prim.word_inc{}));
  \{Pm.Prim.word_adc: P.mask.f(mfo, R, f(Pm.Prim.word_adc{}), d(Pm.Prim.word_adc{}));
  \{Pm.Prim.word_add: P.mask.f(mfo, R, f(Pm.Prim.word_add{}), d(Pm.Prim.word_add{}));
  \{Pm.Prim.word_sub: P.mask.f(mfo, R, f(Pm.Prim.word_sub{}), d(Pm.Prim.word_sub{}));
  \{Pm.Prim.word_mul_go: P.mask.f(mfo, R, f(Pm.Prim.word_mul_go{}), d(Pm.Prim.word_mul_go{}));
  \{Pm.Prim.word_mul: P.mask.f(mfo, R, f(Pm.Prim.word_mul{}), d(Pm.Prim.word_mul{}));
  \{Pm.Prim.word_low: P.mask.f(mfo, R, f(Pm.Prim.word_low{}), d(Pm.Prim.word_low{}));
  \{Pm.Prim.word_pad: P.mask.f(mfo, R, f(Pm.Prim.word_pad{}), d(Pm.Prim.word_pad{}));
  \{Pm.Prim.u32_lit0: f(Pm.Prim.u32_lit0{}); \{Pm.Prim.word_shl_out_con: f(Pm.Prim.word_shl_out_con{}); \{Pm.Prim.word_shl_out: f(Pm.Prim.word_shl_out{});
  \{Pm.Prim.u32_divmod_go_fin: f(Pm.Prim.u32_divmod_go_fin{}); \{Pm.Prim.u32_divmod_go_shl: f(Pm.Prim.u32_divmod_go_shl{}); \{Pm.Prim.u32_divmod_go_rec: f(Pm.Prim.u32_divmod_go_rec{});
  \{Pm.Prim.u32_divmod_go: P.mask.f(mfo, R, f(Pm.Prim.u32_divmod_go{}), d(Pm.Prim.u32_divmod_go{}));
  \{Pm.Prim.u32_div_fin: f(Pm.Prim.u32_div_fin{}); \{Pm.Prim.u32_div_if: f(Pm.Prim.u32_div_if{});
  \{Pm.Prim.u32_div: P.mask.f(ma, R, f(Pm.Prim.u32_div{}), d(Pm.Prim.u32_div{}));
  \{Pm.Prim.u32_mod_fin: f(Pm.Prim.u32_mod_fin{}); \{Pm.Prim.u32_mod_if: f(Pm.Prim.u32_mod_if{});
  \{Pm.Prim.u32_mod: P.mask.f(ma, R, f(Pm.Prim.u32_mod{}), d(Pm.Prim.u32_mod{}));
  \{Pm.Prim.nat_divmod_go: P.mask.f(mfo, R, f(Pm.Prim.nat_divmod_go{}), d(Pm.Prim.nat_divmod_go{}));
  \{Pm.Prim.nat_divmod: P.mask.f(ma, R, f(Pm.Prim.nat_divmod{}), d(Pm.Prim.nat_divmod{}));
  \{Pm.Prim.u32_lit1: f(Pm.Prim.u32_lit1{}); \{Pm.Prim.u32_lit_5: f(Pm.Prim.u32_lit_5{}); \{Pm.Prim.u32_lit_3: f(Pm.Prim.u32_lit_3{}); \{Pm.Prim.u32_lit_f: f(Pm.Prim.u32_lit_f{});
  \{Pm.Prim.u32_lit_01: f(Pm.Prim.u32_lit_01{}); \{Pm.Prim.bool_to_u32: f(Pm.Prim.bool_to_u32{}); \{Pm.Prim.u32_log2_go: f(Pm.Prim.u32_log2_go{});
  \{Pm.Prim.u32_popcount: P.mask.f(ma, R, f(Pm.Prim.u32_popcount{}), d(Pm.Prim.u32_popcount{}));
  \{Pm.Prim.u32_ctz: P.mask.f(ma, R, f(Pm.Prim.u32_ctz{}), d(Pm.Prim.u32_ctz{}));
  \{Pm.Prim.u32_log2: P.mask.f(ma, R, f(Pm.Prim.u32_log2{}), d(Pm.Prim.u32_log2{}));
  \{Pm.Prim.flt: +x => P.mask.f(mf, R, f(Pm.Prim.flt{x}), d(Pm.Prim.flt{x})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Opt(b: Bool, H: Type) -> Type:
  match b:
    case True{}: H
    case False{}: Unit

def at.flag(b: Bool, -R: Type, -x: R, -d: R, -G: R -> Type, -H: Type,
  hd: G(d), ec: {P.mask.f(b, R, x, d) == d : R}, hit: Opt(b, H), use: H -> G(x)) -> G(x):
  match b:
    case True{}:
      use(hit)
    case False{}:
      (%Equal.sym(R, x, d, ec) : G(_); hd)

def at.def(-R: Type, -x: R, -d: R, -G: R -> Type, hd: G(d), ec: {x == d : R}) -> G(x):
  (%Equal.sym(R, x, d, ec) : G(_); hd)

def prim.at(+mf: Bool, +mfo: Bool, +ma: Bool, -R: Type, p: Pm.Prim, -f: Pm.Prim -> R, -d: Pm.Prim -> R, -G: Pm.Prim -> R -> Type,
  hd: @+x: Pm.Prim -> G(x, d(x)),
  e: {prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)) == prim.sees(R, prim.def_f(R, d)) : Pm.Prim -> R -> Type},
  hf: Opt(mf, @+x: Pm.Flt -> G(Pm.Prim.flt{x}, f(Pm.Prim.flt{x}))),
  hfo: Opt(mfo, @+q: FormPrim -> G(form.prim(q), f(form.prim(q)))),
  ha: Opt(ma, @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))))) -> G(p, f(p)):
  match p:
    case Pm.Prim.nat_add{}: at.flag(ma, R, f(Pm.Prim.nat_add{}), d(Pm.Prim.nat_add{}), r => G(Pm.Prim.nat_add{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_add{}), P.point(Pm.Prim, R, Pm.Prim.nat_add{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_add{}), {==}), ha, h => h(AP.nat_add{}))
    case Pm.Prim.nat_sub{}: at.flag(ma, R, f(Pm.Prim.nat_sub{}), d(Pm.Prim.nat_sub{}), r => G(Pm.Prim.nat_sub{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_sub{}), P.point(Pm.Prim, R, Pm.Prim.nat_sub{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_sub{}), {==}), ha, h => h(AP.nat_sub{}))
    case Pm.Prim.nat_mul{}: at.flag(ma, R, f(Pm.Prim.nat_mul{}), d(Pm.Prim.nat_mul{}), r => G(Pm.Prim.nat_mul{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_mul{}), P.point(Pm.Prim, R, Pm.Prim.nat_mul{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_mul{}), {==}), ha, h => h(AP.nat_mul{}))
    case Pm.Prim.nat_double{}: at.flag(ma, R, f(Pm.Prim.nat_double{}), d(Pm.Prim.nat_double{}), r => G(Pm.Prim.nat_double{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_double{}), P.point(Pm.Prim, R, Pm.Prim.nat_double{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_double{}), {==}), ha, h => h(AP.nat_double{}))
    case Pm.Prim.nat_cmp{}: at.flag(ma, R, f(Pm.Prim.nat_cmp{}), d(Pm.Prim.nat_cmp{}), r => G(Pm.Prim.nat_cmp{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_cmp{}), P.point(Pm.Prim, R, Pm.Prim.nat_cmp{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_cmp{}), {==}), ha, h => h(AP.nat_cmp{}))
    case Pm.Prim.nat_is_eq{}: at.flag(ma, R, f(Pm.Prim.nat_is_eq{}), d(Pm.Prim.nat_is_eq{}), r => G(Pm.Prim.nat_is_eq{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_eq{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_eq{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_eq{}), {==}), ha, h => h(AP.nat_is_eq{}))
    case Pm.Prim.nat_is_ne{}: at.flag(ma, R, f(Pm.Prim.nat_is_ne{}), d(Pm.Prim.nat_is_ne{}), r => G(Pm.Prim.nat_is_ne{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_ne{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_ne{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_ne{}), {==}), ha, h => h(AP.nat_is_ne{}))
    case Pm.Prim.nat_is_lt{}: at.flag(ma, R, f(Pm.Prim.nat_is_lt{}), d(Pm.Prim.nat_is_lt{}), r => G(Pm.Prim.nat_is_lt{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_lt{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_lt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_lt{}), {==}), ha, h => h(AP.nat_is_lt{}))
    case Pm.Prim.nat_is_le{}: at.flag(ma, R, f(Pm.Prim.nat_is_le{}), d(Pm.Prim.nat_is_le{}), r => G(Pm.Prim.nat_is_le{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_le{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_le{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_le{}), {==}), ha, h => h(AP.nat_is_le{}))
    case Pm.Prim.nat_is_gt{}: at.flag(ma, R, f(Pm.Prim.nat_is_gt{}), d(Pm.Prim.nat_is_gt{}), r => G(Pm.Prim.nat_is_gt{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_gt{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_gt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_gt{}), {==}), ha, h => h(AP.nat_is_gt{}))
    case Pm.Prim.nat_is_ge{}: at.flag(ma, R, f(Pm.Prim.nat_is_ge{}), d(Pm.Prim.nat_is_ge{}), r => G(Pm.Prim.nat_is_ge{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_is_ge{}), P.point(Pm.Prim, R, Pm.Prim.nat_is_ge{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_is_ge{}), {==}), ha, h => h(AP.nat_is_ge{}))
    case Pm.Prim.nat_min{}: at.flag(ma, R, f(Pm.Prim.nat_min{}), d(Pm.Prim.nat_min{}), r => G(Pm.Prim.nat_min{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_min{}), P.point(Pm.Prim, R, Pm.Prim.nat_min{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_min{}), {==}), ha, h => h(AP.nat_min{}))
    case Pm.Prim.nat_max{}: at.flag(ma, R, f(Pm.Prim.nat_max{}), d(Pm.Prim.nat_max{}), r => G(Pm.Prim.nat_max{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_max{}), P.point(Pm.Prim, R, Pm.Prim.nat_max{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_max{}), {==}), ha, h => h(AP.nat_max{}))
    case Pm.Prim.word_cmp{}: at.flag(ma, R, f(Pm.Prim.word_cmp{}), d(Pm.Prim.word_cmp{}), r => G(Pm.Prim.word_cmp{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.word_cmp{}), P.point(Pm.Prim, R, Pm.Prim.word_cmp{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_cmp{}), {==}), ha, h => h(AP.word_cmp{}))
    case Pm.Prim.word_to_nat{}: at.flag(ma, R, f(Pm.Prim.word_to_nat{}), d(Pm.Prim.word_to_nat{}), r => G(Pm.Prim.word_to_nat{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.word_to_nat{}), P.point(Pm.Prim, R, Pm.Prim.word_to_nat{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_to_nat{}), {==}), ha, h => h(AP.word_to_nat{}))
    case Pm.Prim.u32_add{}: at.flag(ma, R, f(Pm.Prim.u32_add{}), d(Pm.Prim.u32_add{}), r => G(Pm.Prim.u32_add{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_add{}), P.point(Pm.Prim, R, Pm.Prim.u32_add{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_add{}), {==}), ha, h => h(AP.u32_add{}))
    case Pm.Prim.u32_sub{}: at.flag(ma, R, f(Pm.Prim.u32_sub{}), d(Pm.Prim.u32_sub{}), r => G(Pm.Prim.u32_sub{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_sub{}), P.point(Pm.Prim, R, Pm.Prim.u32_sub{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_sub{}), {==}), ha, h => h(AP.u32_sub{}))
    case Pm.Prim.u32_mul{}: at.flag(ma, R, f(Pm.Prim.u32_mul{}), d(Pm.Prim.u32_mul{}), r => G(Pm.Prim.u32_mul{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_mul{}), P.point(Pm.Prim, R, Pm.Prim.u32_mul{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_mul{}), {==}), ha, h => h(AP.u32_mul{}))
    case Pm.Prim.u32_and{}: at.flag(ma, R, f(Pm.Prim.u32_and{}), d(Pm.Prim.u32_and{}), r => G(Pm.Prim.u32_and{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_and{}), P.point(Pm.Prim, R, Pm.Prim.u32_and{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_and{}), {==}), ha, h => h(AP.u32_and{}))
    case Pm.Prim.u32_or{}: at.flag(ma, R, f(Pm.Prim.u32_or{}), d(Pm.Prim.u32_or{}), r => G(Pm.Prim.u32_or{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_or{}), P.point(Pm.Prim, R, Pm.Prim.u32_or{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_or{}), {==}), ha, h => h(AP.u32_or{}))
    case Pm.Prim.u32_xor{}: at.flag(ma, R, f(Pm.Prim.u32_xor{}), d(Pm.Prim.u32_xor{}), r => G(Pm.Prim.u32_xor{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_xor{}), P.point(Pm.Prim, R, Pm.Prim.u32_xor{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_xor{}), {==}), ha, h => h(AP.u32_xor{}))
    case Pm.Prim.u32_not{}: at.flag(ma, R, f(Pm.Prim.u32_not{}), d(Pm.Prim.u32_not{}), r => G(Pm.Prim.u32_not{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_not{}), P.point(Pm.Prim, R, Pm.Prim.u32_not{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_not{}), {==}), ha, h => h(AP.u32_not{}))
    case Pm.Prim.u32_inc{}: at.flag(ma, R, f(Pm.Prim.u32_inc{}), d(Pm.Prim.u32_inc{}), r => G(Pm.Prim.u32_inc{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_inc{}), P.point(Pm.Prim, R, Pm.Prim.u32_inc{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_inc{}), {==}), ha, h => h(AP.u32_inc{}))
    case Pm.Prim.u32_shl{}: at.flag(ma, R, f(Pm.Prim.u32_shl{}), d(Pm.Prim.u32_shl{}), r => G(Pm.Prim.u32_shl{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_shl{}), P.point(Pm.Prim, R, Pm.Prim.u32_shl{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_shl{}), {==}), ha, h => h(AP.u32_shl{}))
    case Pm.Prim.u32_shr{}: at.flag(ma, R, f(Pm.Prim.u32_shr{}), d(Pm.Prim.u32_shr{}), r => G(Pm.Prim.u32_shr{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_shr{}), P.point(Pm.Prim, R, Pm.Prim.u32_shr{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_shr{}), {==}), ha, h => h(AP.u32_shr{}))
    case Pm.Prim.u32_shln{}: at.flag(ma, R, f(Pm.Prim.u32_shln{}), d(Pm.Prim.u32_shln{}), r => G(Pm.Prim.u32_shln{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_shln{}), P.point(Pm.Prim, R, Pm.Prim.u32_shln{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_shln{}), {==}), ha, h => h(AP.u32_shln{}))
    case Pm.Prim.u32_shrn{}: at.flag(ma, R, f(Pm.Prim.u32_shrn{}), d(Pm.Prim.u32_shrn{}), r => G(Pm.Prim.u32_shrn{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_shrn{}), P.point(Pm.Prim, R, Pm.Prim.u32_shrn{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_shrn{}), {==}), ha, h => h(AP.u32_shrn{}))
    case Pm.Prim.u32_cmp{}: at.flag(ma, R, f(Pm.Prim.u32_cmp{}), d(Pm.Prim.u32_cmp{}), r => G(Pm.Prim.u32_cmp{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_cmp{}), P.point(Pm.Prim, R, Pm.Prim.u32_cmp{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_cmp{}), {==}), ha, h => h(AP.u32_cmp{}))
    case Pm.Prim.u32_is_eq{}: at.flag(ma, R, f(Pm.Prim.u32_is_eq{}), d(Pm.Prim.u32_is_eq{}), r => G(Pm.Prim.u32_is_eq{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_eq{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_eq{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_eq{}), {==}), ha, h => h(AP.u32_is_eq{}))
    case Pm.Prim.u32_is_ne{}: at.flag(ma, R, f(Pm.Prim.u32_is_ne{}), d(Pm.Prim.u32_is_ne{}), r => G(Pm.Prim.u32_is_ne{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_ne{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_ne{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_ne{}), {==}), ha, h => h(AP.u32_is_ne{}))
    case Pm.Prim.u32_is_lt{}: at.flag(ma, R, f(Pm.Prim.u32_is_lt{}), d(Pm.Prim.u32_is_lt{}), r => G(Pm.Prim.u32_is_lt{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_lt{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_lt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_lt{}), {==}), ha, h => h(AP.u32_is_lt{}))
    case Pm.Prim.u32_is_le{}: at.flag(ma, R, f(Pm.Prim.u32_is_le{}), d(Pm.Prim.u32_is_le{}), r => G(Pm.Prim.u32_is_le{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_le{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_le{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_le{}), {==}), ha, h => h(AP.u32_is_le{}))
    case Pm.Prim.u32_is_gt{}: at.flag(ma, R, f(Pm.Prim.u32_is_gt{}), d(Pm.Prim.u32_is_gt{}), r => G(Pm.Prim.u32_is_gt{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_gt{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_gt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_gt{}), {==}), ha, h => h(AP.u32_is_gt{}))
    case Pm.Prim.u32_is_ge{}: at.flag(ma, R, f(Pm.Prim.u32_is_ge{}), d(Pm.Prim.u32_is_ge{}), r => G(Pm.Prim.u32_is_ge{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_ge{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_ge{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_ge{}), {==}), ha, h => h(AP.u32_is_ge{}))
    case Pm.Prim.u32_is_zero{}: at.flag(ma, R, f(Pm.Prim.u32_is_zero{}), d(Pm.Prim.u32_is_zero{}), r => G(Pm.Prim.u32_is_zero{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_is_zero{}), P.point(Pm.Prim, R, Pm.Prim.u32_is_zero{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_is_zero{}), {==}), ha, h => h(AP.u32_is_zero{}))
    case Pm.Prim.u32_min{}: at.flag(ma, R, f(Pm.Prim.u32_min{}), d(Pm.Prim.u32_min{}), r => G(Pm.Prim.u32_min{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_min{}), P.point(Pm.Prim, R, Pm.Prim.u32_min{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_min{}), {==}), ha, h => h(AP.u32_min{}))
    case Pm.Prim.u32_max{}: at.flag(ma, R, f(Pm.Prim.u32_max{}), d(Pm.Prim.u32_max{}), r => G(Pm.Prim.u32_max{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_max{}), P.point(Pm.Prim, R, Pm.Prim.u32_max{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_max{}), {==}), ha, h => h(AP.u32_max{}))
    case Pm.Prim.u32_to_nat{}: at.flag(ma, R, f(Pm.Prim.u32_to_nat{}), d(Pm.Prim.u32_to_nat{}), r => G(Pm.Prim.u32_to_nat{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_to_nat{}), P.point(Pm.Prim, R, Pm.Prim.u32_to_nat{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_to_nat{}), {==}), ha, h => h(AP.u32_to_nat{}))
    case Pm.Prim.u32_from_nat{}: at.flag(ma, R, f(Pm.Prim.u32_from_nat{}), d(Pm.Prim.u32_from_nat{}), r => G(Pm.Prim.u32_from_nat{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_from_nat{}), P.point(Pm.Prim, R, Pm.Prim.u32_from_nat{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_from_nat{}), {==}), ha, h => h(AP.u32_from_nat{}))
    case Pm.Prim.byte_is_eq{}: at.flag(ma, R, f(Pm.Prim.byte_is_eq{}), d(Pm.Prim.byte_is_eq{}), r => G(Pm.Prim.byte_is_eq{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.byte_is_eq{}), P.point(Pm.Prim, R, Pm.Prim.byte_is_eq{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.byte_is_eq{}), {==}), ha, h => h(AP.byte_is_eq{}))
    case Pm.Prim.byte_from_u32{}: at.flag(ma, R, f(Pm.Prim.byte_from_u32{}), d(Pm.Prim.byte_from_u32{}), r => G(Pm.Prim.byte_from_u32{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.byte_from_u32{}), P.point(Pm.Prim, R, Pm.Prim.byte_from_u32{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.byte_from_u32{}), {==}), ha, h => h(AP.byte_from_u32{}))
    case Pm.Prim.byte_to_u32{}: at.flag(ma, R, f(Pm.Prim.byte_to_u32{}), d(Pm.Prim.byte_to_u32{}), r => G(Pm.Prim.byte_to_u32{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.byte_to_u32{}), P.point(Pm.Prim, R, Pm.Prim.byte_to_u32{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.byte_to_u32{}), {==}), ha, h => h(AP.byte_to_u32{}))
    case Pm.Prim.bool_not{}: at.def(R, f(Pm.Prim.bool_not{}), d(Pm.Prim.bool_not{}), r => G(Pm.Prim.bool_not{}, r), hd(Pm.Prim.bool_not{}), P.point(Pm.Prim, R, Pm.Prim.bool_not{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_not{}), {==}))
    case Pm.Prim.bool_and{}: at.def(R, f(Pm.Prim.bool_and{}), d(Pm.Prim.bool_and{}), r => G(Pm.Prim.bool_and{}, r), hd(Pm.Prim.bool_and{}), P.point(Pm.Prim, R, Pm.Prim.bool_and{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_and{}), {==}))
    case Pm.Prim.bool_or{}: at.def(R, f(Pm.Prim.bool_or{}), d(Pm.Prim.bool_or{}), r => G(Pm.Prim.bool_or{}, r), hd(Pm.Prim.bool_or{}), P.point(Pm.Prim, R, Pm.Prim.bool_or{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_or{}), {==}))
    case Pm.Prim.bool_xor{}: at.def(R, f(Pm.Prim.bool_xor{}), d(Pm.Prim.bool_xor{}), r => G(Pm.Prim.bool_xor{}, r), hd(Pm.Prim.bool_xor{}), P.point(Pm.Prim, R, Pm.Prim.bool_xor{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_xor{}), {==}))
    case Pm.Prim.bool_cmp{}: at.def(R, f(Pm.Prim.bool_cmp{}), d(Pm.Prim.bool_cmp{}), r => G(Pm.Prim.bool_cmp{}, r), hd(Pm.Prim.bool_cmp{}), P.point(Pm.Prim, R, Pm.Prim.bool_cmp{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_cmp{}), {==}))
    case Pm.Prim.bool_full_add{}: at.def(R, f(Pm.Prim.bool_full_add{}), d(Pm.Prim.bool_full_add{}), r => G(Pm.Prim.bool_full_add{}, r), hd(Pm.Prim.bool_full_add{}), P.point(Pm.Prim, R, Pm.Prim.bool_full_add{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_full_add{}), {==}))
    case Pm.Prim.bool_pick{}: at.def(R, f(Pm.Prim.bool_pick{}), d(Pm.Prim.bool_pick{}), r => G(Pm.Prim.bool_pick{}, r), hd(Pm.Prim.bool_pick{}), P.point(Pm.Prim, R, Pm.Prim.bool_pick{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_pick{}), {==}))
    case Pm.Prim.cmp_is_eq{}: at.def(R, f(Pm.Prim.cmp_is_eq{}), d(Pm.Prim.cmp_is_eq{}), r => G(Pm.Prim.cmp_is_eq{}, r), hd(Pm.Prim.cmp_is_eq{}), P.point(Pm.Prim, R, Pm.Prim.cmp_is_eq{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.cmp_is_eq{}), {==}))
    case Pm.Prim.cmp_is_lt{}: at.def(R, f(Pm.Prim.cmp_is_lt{}), d(Pm.Prim.cmp_is_lt{}), r => G(Pm.Prim.cmp_is_lt{}, r), hd(Pm.Prim.cmp_is_lt{}), P.point(Pm.Prim, R, Pm.Prim.cmp_is_lt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.cmp_is_lt{}), {==}))
    case Pm.Prim.cmp_is_le{}: at.def(R, f(Pm.Prim.cmp_is_le{}), d(Pm.Prim.cmp_is_le{}), r => G(Pm.Prim.cmp_is_le{}, r), hd(Pm.Prim.cmp_is_le{}), P.point(Pm.Prim, R, Pm.Prim.cmp_is_le{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.cmp_is_le{}), {==}))
    case Pm.Prim.cmp_is_gt{}: at.def(R, f(Pm.Prim.cmp_is_gt{}), d(Pm.Prim.cmp_is_gt{}), r => G(Pm.Prim.cmp_is_gt{}, r), hd(Pm.Prim.cmp_is_gt{}), P.point(Pm.Prim, R, Pm.Prim.cmp_is_gt{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.cmp_is_gt{}), {==}))
    case Pm.Prim.cmp_is_ge{}: at.def(R, f(Pm.Prim.cmp_is_ge{}), d(Pm.Prim.cmp_is_ge{}), r => G(Pm.Prim.cmp_is_ge{}, r), hd(Pm.Prim.cmp_is_ge{}), P.point(Pm.Prim, R, Pm.Prim.cmp_is_ge{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.cmp_is_ge{}), {==}))
    case Pm.Prim.word_zero{}: at.def(R, f(Pm.Prim.word_zero{}), d(Pm.Prim.word_zero{}), r => G(Pm.Prim.word_zero{}, r), hd(Pm.Prim.word_zero{}), P.point(Pm.Prim, R, Pm.Prim.word_zero{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_zero{}), {==}))
    case Pm.Prim.word_not{}: at.flag(mfo, R, f(Pm.Prim.word_not{}), d(Pm.Prim.word_not{}), r => G(Pm.Prim.word_not{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_not{}), P.point(Pm.Prim, R, Pm.Prim.word_not{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_not{}), {==}), hfo, h => h(FP.word_not{}))
    case Pm.Prim.word_and{}: at.flag(mfo, R, f(Pm.Prim.word_and{}), d(Pm.Prim.word_and{}), r => G(Pm.Prim.word_and{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_and{}), P.point(Pm.Prim, R, Pm.Prim.word_and{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_and{}), {==}), hfo, h => h(FP.word_and{}))
    case Pm.Prim.word_or{}: at.flag(mfo, R, f(Pm.Prim.word_or{}), d(Pm.Prim.word_or{}), r => G(Pm.Prim.word_or{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_or{}), P.point(Pm.Prim, R, Pm.Prim.word_or{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_or{}), {==}), hfo, h => h(FP.word_or{}))
    case Pm.Prim.word_xor{}: at.flag(mfo, R, f(Pm.Prim.word_xor{}), d(Pm.Prim.word_xor{}), r => G(Pm.Prim.word_xor{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_xor{}), P.point(Pm.Prim, R, Pm.Prim.word_xor{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_xor{}), {==}), hfo, h => h(FP.word_xor{}))
    case Pm.Prim.word_shl_put{}: at.def(R, f(Pm.Prim.word_shl_put{}), d(Pm.Prim.word_shl_put{}), r => G(Pm.Prim.word_shl_put{}, r), hd(Pm.Prim.word_shl_put{}), P.point(Pm.Prim, R, Pm.Prim.word_shl_put{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shl_put{}), {==}))
    case Pm.Prim.word_shl{}: at.flag(mfo, R, f(Pm.Prim.word_shl{}), d(Pm.Prim.word_shl{}), r => G(Pm.Prim.word_shl{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_shl{}), P.point(Pm.Prim, R, Pm.Prim.word_shl{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shl{}), {==}), hfo, h => h(FP.word_shl{}))
    case Pm.Prim.word_shr_pad{}: at.def(R, f(Pm.Prim.word_shr_pad{}), d(Pm.Prim.word_shr_pad{}), r => G(Pm.Prim.word_shr_pad{}, r), hd(Pm.Prim.word_shr_pad{}), P.point(Pm.Prim, R, Pm.Prim.word_shr_pad{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shr_pad{}), {==}))
    case Pm.Prim.word_shr{}: at.flag(mfo, R, f(Pm.Prim.word_shr{}), d(Pm.Prim.word_shr{}), r => G(Pm.Prim.word_shr{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_shr{}), P.point(Pm.Prim, R, Pm.Prim.word_shr{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shr{}), {==}), hfo, h => h(FP.word_shr{}))
    case Pm.Prim.word_cmp_fin{}: at.def(R, f(Pm.Prim.word_cmp_fin{}), d(Pm.Prim.word_cmp_fin{}), r => G(Pm.Prim.word_cmp_fin{}, r), hd(Pm.Prim.word_cmp_fin{}), P.point(Pm.Prim, R, Pm.Prim.word_cmp_fin{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_cmp_fin{}), {==}))
    case Pm.Prim.word_inc{}: at.flag(mfo, R, f(Pm.Prim.word_inc{}), d(Pm.Prim.word_inc{}), r => G(Pm.Prim.word_inc{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_inc{}), P.point(Pm.Prim, R, Pm.Prim.word_inc{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_inc{}), {==}), hfo, h => h(FP.word_inc{}))
    case Pm.Prim.word_adc{}: at.flag(mfo, R, f(Pm.Prim.word_adc{}), d(Pm.Prim.word_adc{}), r => G(Pm.Prim.word_adc{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_adc{}), P.point(Pm.Prim, R, Pm.Prim.word_adc{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_adc{}), {==}), hfo, h => h(FP.word_adc{}))
    case Pm.Prim.word_add{}: at.flag(mfo, R, f(Pm.Prim.word_add{}), d(Pm.Prim.word_add{}), r => G(Pm.Prim.word_add{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_add{}), P.point(Pm.Prim, R, Pm.Prim.word_add{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_add{}), {==}), hfo, h => h(FP.word_add{}))
    case Pm.Prim.word_sub{}: at.flag(mfo, R, f(Pm.Prim.word_sub{}), d(Pm.Prim.word_sub{}), r => G(Pm.Prim.word_sub{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_sub{}), P.point(Pm.Prim, R, Pm.Prim.word_sub{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_sub{}), {==}), hfo, h => h(FP.word_sub{}))
    case Pm.Prim.word_mul_go{}: at.flag(mfo, R, f(Pm.Prim.word_mul_go{}), d(Pm.Prim.word_mul_go{}), r => G(Pm.Prim.word_mul_go{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_mul_go{}), P.point(Pm.Prim, R, Pm.Prim.word_mul_go{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_mul_go{}), {==}), hfo, h => h(FP.word_mul_go{}))
    case Pm.Prim.word_mul{}: at.flag(mfo, R, f(Pm.Prim.word_mul{}), d(Pm.Prim.word_mul{}), r => G(Pm.Prim.word_mul{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_mul{}), P.point(Pm.Prim, R, Pm.Prim.word_mul{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_mul{}), {==}), hfo, h => h(FP.word_mul{}))
    case Pm.Prim.word_low{}: at.flag(mfo, R, f(Pm.Prim.word_low{}), d(Pm.Prim.word_low{}), r => G(Pm.Prim.word_low{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_low{}), P.point(Pm.Prim, R, Pm.Prim.word_low{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_low{}), {==}), hfo, h => h(FP.word_low{}))
    case Pm.Prim.word_pad{}: at.flag(mfo, R, f(Pm.Prim.word_pad{}), d(Pm.Prim.word_pad{}), r => G(Pm.Prim.word_pad{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.word_pad{}), P.point(Pm.Prim, R, Pm.Prim.word_pad{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_pad{}), {==}), hfo, h => h(FP.word_pad{}))
    case Pm.Prim.u32_lit0{}: at.def(R, f(Pm.Prim.u32_lit0{}), d(Pm.Prim.u32_lit0{}), r => G(Pm.Prim.u32_lit0{}, r), hd(Pm.Prim.u32_lit0{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit0{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit0{}), {==}))
    case Pm.Prim.word_shl_out_con{}: at.def(R, f(Pm.Prim.word_shl_out_con{}), d(Pm.Prim.word_shl_out_con{}), r => G(Pm.Prim.word_shl_out_con{}, r), hd(Pm.Prim.word_shl_out_con{}), P.point(Pm.Prim, R, Pm.Prim.word_shl_out_con{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shl_out_con{}), {==}))
    case Pm.Prim.word_shl_out{}: at.def(R, f(Pm.Prim.word_shl_out{}), d(Pm.Prim.word_shl_out{}), r => G(Pm.Prim.word_shl_out{}, r), hd(Pm.Prim.word_shl_out{}), P.point(Pm.Prim, R, Pm.Prim.word_shl_out{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.word_shl_out{}), {==}))
    case Pm.Prim.u32_divmod_go_fin{}: at.def(R, f(Pm.Prim.u32_divmod_go_fin{}), d(Pm.Prim.u32_divmod_go_fin{}), r => G(Pm.Prim.u32_divmod_go_fin{}, r), hd(Pm.Prim.u32_divmod_go_fin{}), P.point(Pm.Prim, R, Pm.Prim.u32_divmod_go_fin{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_divmod_go_fin{}), {==}))
    case Pm.Prim.u32_divmod_go_shl{}: at.def(R, f(Pm.Prim.u32_divmod_go_shl{}), d(Pm.Prim.u32_divmod_go_shl{}), r => G(Pm.Prim.u32_divmod_go_shl{}, r), hd(Pm.Prim.u32_divmod_go_shl{}), P.point(Pm.Prim, R, Pm.Prim.u32_divmod_go_shl{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_divmod_go_shl{}), {==}))
    case Pm.Prim.u32_divmod_go_rec{}: at.def(R, f(Pm.Prim.u32_divmod_go_rec{}), d(Pm.Prim.u32_divmod_go_rec{}), r => G(Pm.Prim.u32_divmod_go_rec{}, r), hd(Pm.Prim.u32_divmod_go_rec{}), P.point(Pm.Prim, R, Pm.Prim.u32_divmod_go_rec{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_divmod_go_rec{}), {==}))
    case Pm.Prim.u32_divmod_go{}: at.flag(mfo, R, f(Pm.Prim.u32_divmod_go{}), d(Pm.Prim.u32_divmod_go{}), r => G(Pm.Prim.u32_divmod_go{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.u32_divmod_go{}), P.point(Pm.Prim, R, Pm.Prim.u32_divmod_go{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_divmod_go{}), {==}), hfo, h => h(FP.u32_divmod_go{}))
    case Pm.Prim.u32_div_fin{}: at.def(R, f(Pm.Prim.u32_div_fin{}), d(Pm.Prim.u32_div_fin{}), r => G(Pm.Prim.u32_div_fin{}, r), hd(Pm.Prim.u32_div_fin{}), P.point(Pm.Prim, R, Pm.Prim.u32_div_fin{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_div_fin{}), {==}))
    case Pm.Prim.u32_div_if{}: at.def(R, f(Pm.Prim.u32_div_if{}), d(Pm.Prim.u32_div_if{}), r => G(Pm.Prim.u32_div_if{}, r), hd(Pm.Prim.u32_div_if{}), P.point(Pm.Prim, R, Pm.Prim.u32_div_if{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_div_if{}), {==}))
    case Pm.Prim.u32_div{}: at.flag(ma, R, f(Pm.Prim.u32_div{}), d(Pm.Prim.u32_div{}), r => G(Pm.Prim.u32_div{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_div{}), P.point(Pm.Prim, R, Pm.Prim.u32_div{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_div{}), {==}), ha, h => h(AP.u32_div{}))
    case Pm.Prim.u32_mod_fin{}: at.def(R, f(Pm.Prim.u32_mod_fin{}), d(Pm.Prim.u32_mod_fin{}), r => G(Pm.Prim.u32_mod_fin{}, r), hd(Pm.Prim.u32_mod_fin{}), P.point(Pm.Prim, R, Pm.Prim.u32_mod_fin{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_mod_fin{}), {==}))
    case Pm.Prim.u32_mod_if{}: at.def(R, f(Pm.Prim.u32_mod_if{}), d(Pm.Prim.u32_mod_if{}), r => G(Pm.Prim.u32_mod_if{}, r), hd(Pm.Prim.u32_mod_if{}), P.point(Pm.Prim, R, Pm.Prim.u32_mod_if{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_mod_if{}), {==}))
    case Pm.Prim.u32_mod{}: at.flag(ma, R, f(Pm.Prim.u32_mod{}), d(Pm.Prim.u32_mod{}), r => G(Pm.Prim.u32_mod{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_mod{}), P.point(Pm.Prim, R, Pm.Prim.u32_mod{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_mod{}), {==}), ha, h => h(AP.u32_mod{}))
    case Pm.Prim.nat_divmod_go{}: at.flag(mfo, R, f(Pm.Prim.nat_divmod_go{}), d(Pm.Prim.nat_divmod_go{}), r => G(Pm.Prim.nat_divmod_go{}, r), @+q: FormPrim -> G(form.prim(q), f(form.prim(q))), hd(Pm.Prim.nat_divmod_go{}), P.point(Pm.Prim, R, Pm.Prim.nat_divmod_go{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_divmod_go{}), {==}), hfo, h => h(FP.nat_divmod_go{}))
    case Pm.Prim.nat_divmod{}: at.flag(ma, R, f(Pm.Prim.nat_divmod{}), d(Pm.Prim.nat_divmod{}), r => G(Pm.Prim.nat_divmod{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.nat_divmod{}), P.point(Pm.Prim, R, Pm.Prim.nat_divmod{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.nat_divmod{}), {==}), ha, h => h(AP.nat_divmod{}))
    case Pm.Prim.u32_lit1{}: at.def(R, f(Pm.Prim.u32_lit1{}), d(Pm.Prim.u32_lit1{}), r => G(Pm.Prim.u32_lit1{}, r), hd(Pm.Prim.u32_lit1{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit1{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit1{}), {==}))
    case Pm.Prim.u32_lit_5{}: at.def(R, f(Pm.Prim.u32_lit_5{}), d(Pm.Prim.u32_lit_5{}), r => G(Pm.Prim.u32_lit_5{}, r), hd(Pm.Prim.u32_lit_5{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit_5{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit_5{}), {==}))
    case Pm.Prim.u32_lit_3{}: at.def(R, f(Pm.Prim.u32_lit_3{}), d(Pm.Prim.u32_lit_3{}), r => G(Pm.Prim.u32_lit_3{}, r), hd(Pm.Prim.u32_lit_3{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit_3{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit_3{}), {==}))
    case Pm.Prim.u32_lit_f{}: at.def(R, f(Pm.Prim.u32_lit_f{}), d(Pm.Prim.u32_lit_f{}), r => G(Pm.Prim.u32_lit_f{}, r), hd(Pm.Prim.u32_lit_f{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit_f{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit_f{}), {==}))
    case Pm.Prim.u32_lit_01{}: at.def(R, f(Pm.Prim.u32_lit_01{}), d(Pm.Prim.u32_lit_01{}), r => G(Pm.Prim.u32_lit_01{}, r), hd(Pm.Prim.u32_lit_01{}), P.point(Pm.Prim, R, Pm.Prim.u32_lit_01{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_lit_01{}), {==}))
    case Pm.Prim.bool_to_u32{}: at.def(R, f(Pm.Prim.bool_to_u32{}), d(Pm.Prim.bool_to_u32{}), r => G(Pm.Prim.bool_to_u32{}, r), hd(Pm.Prim.bool_to_u32{}), P.point(Pm.Prim, R, Pm.Prim.bool_to_u32{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.bool_to_u32{}), {==}))
    case Pm.Prim.u32_log2_go{}: at.def(R, f(Pm.Prim.u32_log2_go{}), d(Pm.Prim.u32_log2_go{}), r => G(Pm.Prim.u32_log2_go{}, r), hd(Pm.Prim.u32_log2_go{}), P.point(Pm.Prim, R, Pm.Prim.u32_log2_go{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_log2_go{}), {==}))
    case Pm.Prim.u32_popcount{}: at.flag(ma, R, f(Pm.Prim.u32_popcount{}), d(Pm.Prim.u32_popcount{}), r => G(Pm.Prim.u32_popcount{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_popcount{}), P.point(Pm.Prim, R, Pm.Prim.u32_popcount{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_popcount{}), {==}), ha, h => h(AP.u32_popcount{}))
    case Pm.Prim.u32_ctz{}: at.flag(ma, R, f(Pm.Prim.u32_ctz{}), d(Pm.Prim.u32_ctz{}), r => G(Pm.Prim.u32_ctz{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_ctz{}), P.point(Pm.Prim, R, Pm.Prim.u32_ctz{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_ctz{}), {==}), ha, h => h(AP.u32_ctz{}))
    case Pm.Prim.u32_log2{}: at.flag(ma, R, f(Pm.Prim.u32_log2{}), d(Pm.Prim.u32_log2{}), r => G(Pm.Prim.u32_log2{}, r), @+q: ArithPrim -> G(arith.prim(q), f(arith.prim(q))), hd(Pm.Prim.u32_log2{}), P.point(Pm.Prim, R, Pm.Prim.u32_log2{}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.u32_log2{}), {==}), ha, h => h(AP.u32_log2{}))
    case Pm.Prim.flt{+x}: at.flag(mf, R, f(Pm.Prim.flt{x}), d(Pm.Prim.flt{x}), r => G(Pm.Prim.flt{x}, r), @+y: Pm.Flt -> G(Pm.Prim.flt{y}, f(Pm.Prim.flt{y})), hd(Pm.Prim.flt{x}), P.point(Pm.Prim, R, Pm.Prim.flt{x}, prim.sees(R, prim.mask(mf, mfo, ma, R, f, d)), prim.sees(R, prim.def_f(R, d)), e, d(Pm.Prim.flt{x}), {==}), hf, h => h(x))

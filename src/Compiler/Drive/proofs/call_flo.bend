# Calls: the defs that are an operation on floats
# ===============================================
#
# Face takes some of the defs that Prims recognizes for one instruction (Flt.flo). K gives for
# the call of such a def what the operation gives (two, one).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/f32.bend as F32
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Prims/proofs/good.bend as G
import ../../Prims/proofs/fl_ops.bend as Po
import ../../Build/impl.bend as Bd
import ../../Build/proofs/prims.bend as Bp
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/kit.bend as Kt
import ./den.bend as D
import ./call_num.bend as Nu
import ./call_prim.bend as Pr

# The defs
# --------

# the def of the operation o
def Def(o: F32.Flo) -> Pm.Flt:
  match o:
    case F32.Flo.add{}:
      Pm.Flt.f32_add{}
    case F32.Flo.sub{}:
      Pm.Flt.f32_sub{}
    case F32.Flo.mul{}:
      Pm.Flt.f32_mul{}
    case F32.Flo.div{}:
      Pm.Flt.f32_div{}
    case F32.Flo.sqrt{}:
      Pm.Flt.f32_sqrt{}
    case F32.Flo.floor{}:
      Pm.Flt.f32_floor{}
    case F32.Flo.ceil{}:
      Pm.Flt.f32_ceil{}
    case F32.Flo.trunc{}:
      Pm.Flt.f32_trunc{}
    case F32.Flo.convert{}:
      Pm.Flt.f32_convert{}

def P(o: F32.Flo) -> Pm.Prim:
  Pm.Prim.flt{Def(o)}

def def.is(f: Pm.Flt, +o: F32.Flo, h: {Fc.Flt.flo(f) == Some{o} : Maybe<&2, F32.Flo>}) -> {f == Def(o) : Pm.Flt}:
  match f:
    case Pm.Flt.f32_bits{}:
      Kt.none.some(F32.Flo, {Pm.Flt.f32_bits{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2143289344{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_2143289344{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_nan{}:
      Kt.none.some(F32.Flo, {Pm.Flt.f32_nan{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_canon_if{}:
      Kt.none.some(F32.Flo, {Pm.Flt.f32_canon_if{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2147483647{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_2147483647{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2139095041{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_2139095041{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_canon{}:
      Kt.none.some(F32.Flo, {Pm.Flt.f32_canon{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_out{}:
      Kt.none.some(F32.Flo, {Pm.Flt.f32_out{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_cat{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_cat{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.pack_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.pack_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_high{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_high{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_split{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_split{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.pack{}:
      Kt.none.some(F32.Flo, {Pm.Flt.pack{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.inf{}:
      Kt.none.some(F32.Flo, {Pm.Flt.inf{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.zero{}:
      Kt.none.some(F32.Flo, {Pm.Flt.zero{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_if{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_if{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_is_zero{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_is_zero{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_2{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_65536{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_65536{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.offset{}:
      Kt.none.some(F32.Flo, {Pm.Flt.offset{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.bias{}:
      Kt.none.some(F32.Flo, {Pm.Flt.bias{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.emin{}:
      Kt.none.some(F32.Flo, {Pm.Flt.emin{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_resize{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_resize{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.dir_is_up{}:
      Kt.none.some(F32.Flo, {Pm.Flt.dir_is_up{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_field{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_field{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.inf_field{}:
      Kt.none.some(F32.Flo, {Pm.Flt.inf_field{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_bits{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_bits{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_up{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_up{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.jam{}:
      Kt.none.some(F32.Flo, {Pm.Flt.jam{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.shr_jam_step{}:
      Kt.none.some(F32.Flo, {Pm.Flt.shr_jam_step{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.shr_jam{}:
      Kt.none.some(F32.Flo, {Pm.Flt.shr_jam{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_3{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lit_3{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_final{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_final{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_wide{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round_wide{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.normalize_if{}:
      Kt.none.some(F32.Flo, {Pm.Flt.normalize_if{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_msb_go{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_msb_go{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_msb{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_msb{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.normalize{}:
      Kt.none.some(F32.Flo, {Pm.Flt.normalize{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round{}:
      Kt.none.some(F32.Flo, {Pm.Flt.round{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.class_round{}:
      Kt.none.some(F32.Flo, {Pm.Flt.class_round{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_resize{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_resize{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_diff{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum_diff{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_signed{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum_signed{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_align{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum_align{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_order{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum_order{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sum{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.add_class{}:
      Kt.none.some(F32.Flo, {Pm.Flt.add_class{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_push{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_push{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_top{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_top{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.classify_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_is_ones{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_is_ones{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_mag{}:
      Kt.none.some(F32.Flo, {Pm.Flt.classify_mag{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_sign{}:
      Kt.none.some(F32.Flo, {Pm.Flt.classify_sign{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack_sign{}:
      Kt.none.some(F32.Flo, {Pm.Flt.unpack_sign{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.unpack_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack{}:
      Kt.none.some(F32.Flo, {Pm.Flt.unpack{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify{}:
      Kt.none.some(F32.Flo, {Pm.Flt.classify{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.add{}:
      Kt.none.some(F32.Flo, {Pm.Flt.add{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_add{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.add{}, o, Kt.some.inj(F32.Flo, F32.Flo.add{}, o, h))
    case Pm.Flt.with_sign{}:
      Kt.none.some(F32.Flo, {Pm.Flt.with_sign{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.width{}:
      Kt.none.some(F32.Flo, {Pm.Flt.width{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.neg{}:
      Kt.none.some(F32.Flo, {Pm.Flt.neg{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sub{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sub{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_sub{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.sub{}, o, Kt.some.inj(F32.Flo, F32.Flo.sub{}, o, h))
    case Pm.Flt.real_mul{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_mul{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.mul_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.class_sign{}:
      Kt.none.some(F32.Flo, {Pm.Flt.class_sign{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul_class{}:
      Kt.none.some(F32.Flo, {Pm.Flt.mul_class{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul{}:
      Kt.none.some(F32.Flo, {Pm.Flt.mul{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_mul{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.mul{}, o, Kt.some.inj(F32.Flo, F32.Flo.mul{}, o, h))
    case Pm.Flt.real_div_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_div_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_fin{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_divmod_fin{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_shl{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_divmod_shl{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_rec{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_divmod_rec{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sd_divmod{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_div{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_div{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.div_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div_class{}:
      Kt.none.some(F32.Flo, {Pm.Flt.div_class{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div{}:
      Kt.none.some(F32.Flo, {Pm.Flt.div{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_div{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.div{}, o, Kt.some.inj(F32.Flo, F32.Flo.div{}, o, h))
    case Pm.Flt.real_sqrt_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_sqrt_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.isqrt_step{}:
      Kt.none.some(F32.Flo, {Pm.Flt.isqrt_step{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.isqrt{}:
      Kt.none.some(F32.Flo, {Pm.Flt.isqrt{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_sqrt{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_sqrt{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt_num{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sqrt_num{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt_class{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sqrt_class{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt{}:
      Kt.none.some(F32.Flo, {Pm.Flt.sqrt{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_sqrt{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.sqrt{}, o, Kt.some.inj(F32.Flo, F32.Flo.sqrt{}, o, h))
    case Pm.Flt.lsb{}:
      Kt.none.some(F32.Flo, {Pm.Flt.lsb{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_integral_of{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_integral_of{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_integral{}:
      Kt.none.some(F32.Flo, {Pm.Flt.real_integral{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.integral_class{}:
      Kt.none.some(F32.Flo, {Pm.Flt.integral_class{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.integral{}:
      Kt.none.some(F32.Flo, {Pm.Flt.integral{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_floor{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.floor{}, o, Kt.some.inj(F32.Flo, F32.Flo.floor{}, o, h))
    case Pm.Flt.f32_ceil{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.ceil{}, o, Kt.some.inj(F32.Flo, F32.Flo.ceil{}, o, h))
    case Pm.Flt.f32_trunc{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.trunc{}, o, Kt.some.inj(F32.Flo, F32.Flo.trunc{}, o, h))
    case Pm.Flt.convert_u{}:
      Kt.none.some(F32.Flo, {Pm.Flt.convert_u{} == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_convert{}:
      Equal.cong(F32.Flo, Pm.Flt, x => Def(x), F32.Flo.convert{}, o, Kt.some.inj(F32.Flo, F32.Flo.convert{}, o, h))

# The calls
# ---------

def two(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(32n), +b: Word(32n), g: {F32.Flo.is_two(o) == True{} : Bool}) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))):
  match o:
    case F32.Flo.add{}:
      Pr.two(P(F32.Flo.add{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, F32.Float32.add(a, b)), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, F32.Float32.add(a, b)), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, F32.Float32.add(a, b)), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, F32.Float32.add(a, b)),
        Po.f32_add(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.add{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sub{}:
      Pr.two(P(F32.Flo.sub{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, F32.Float32.sub(a, b)), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, F32.Float32.sub(a, b)), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, F32.Float32.sub(a, b)), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, F32.Float32.sub(a, b)),
        Po.f32_sub(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.sub{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.mul{}:
      Pr.two(P(F32.Flo.mul{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, F32.Float32.mul(a, b)), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, F32.Float32.mul(a, b)), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, F32.Float32.mul(a, b)), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, F32.Float32.mul(a, b)),
        Po.f32_mul(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.mul{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.div{}:
      Pr.two(P(F32.Flo.div{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, F32.Float32.div(a, b)), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, F32.Float32.div(a, b)), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, F32.Float32.div(a, b)), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, F32.Float32.div(a, b)),
        Po.f32_div(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.div{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sqrt{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(F32.Flo.sqrt{}, a, b))), g)
    case F32.Flo.floor{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(F32.Flo.floor{}, a, b))), g)
    case F32.Flo.ceil{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(F32.Flo.ceil{}, a, b))), g)
    case F32.Flo.trunc{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(F32.Flo.trunc{}, a, b))), g)
    case F32.Flo.convert{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(F32.Flo.convert{}, a, b))), g)

def one(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(32n), g: {F32.Flo.is_two(o) == False{} : Bool}) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))):
  match o:
    case F32.Flo.add{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(F32.Flo.add{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sub{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(F32.Flo.sub{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.mul{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(F32.Flo.mul{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.div{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(F32.Flo.div{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sqrt{}:
      Pr.one(P(F32.Flo.sqrt{}), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, F32.Float32.sqrt(a)), D.K.word(32n, a), D.K.word(32n, F32.Float32.sqrt(a)), Nu.val.word(32n, a), Nu.val.word(32n, F32.Float32.sqrt(a)), Nu.dat.word(32n, a), Nu.dat.word(32n, F32.Float32.sqrt(a)),
        Po.f32_sqrt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.sqrt{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.floor{}:
      Pr.one(P(F32.Flo.floor{}), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, F32.Float32.floor(a)), D.K.word(32n, a), D.K.word(32n, F32.Float32.floor(a)), Nu.val.word(32n, a), Nu.val.word(32n, F32.Float32.floor(a)), Nu.dat.word(32n, a), Nu.dat.word(32n, F32.Float32.floor(a)),
        Po.f32_floor(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.floor{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.ceil{}:
      Pr.one(P(F32.Flo.ceil{}), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, F32.Float32.ceil(a)), D.K.word(32n, a), D.K.word(32n, F32.Float32.ceil(a)), Nu.val.word(32n, a), Nu.val.word(32n, F32.Float32.ceil(a)), Nu.dat.word(32n, a), Nu.dat.word(32n, F32.Float32.ceil(a)),
        Po.f32_ceil(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.ceil{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.trunc{}:
      Pr.one(P(F32.Flo.trunc{}), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, F32.Float32.trunc(a)), D.K.word(32n, a), D.K.word(32n, F32.Float32.trunc(a)), Nu.val.word(32n, a), Nu.val.word(32n, F32.Float32.trunc(a)), Nu.dat.word(32n, a), Nu.dat.word(32n, F32.Float32.trunc(a)),
        Po.f32_trunc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.trunc{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.convert{}:
      Pr.one(P(F32.Flo.convert{}), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, F32.Float32.convert(a)), D.K.word(32n, a), D.K.word(32n, F32.Float32.convert(a)), Nu.val.word(32n, a), Nu.val.word(32n, F32.Float32.convert(a)), Nu.dat.word(32n, a), Nu.dat.word(32n, F32.Float32.convert(a)),
        Po.f32_convert(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.convert{}), h), Bk.Quan.Q1{}, {==}, a))

# The numbers
# -----------

def whole(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Sd.Word.resize(p, p, t), t, whole(p, t))

def float(+a: Word(32n)) -> {Nt.Number.float(Nt.Number.word{32n, a}) == Some{a} : Maybe<&2, Word(32n)>}:
  Equal.cong(Word(32n), Maybe<&2, Word(32n)>, x => Some{x}, Sd.Word.resize(32n, 32n, a), a, whole(32n, a))

def run(two: Bool, +o: F32.Flo, +a: Word(32n), +b: Word(32n), h: {F32.Flo.is_two(o) == two : Bool}) ->
  {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}) == Nt.Flo.number(two, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}:
  %h : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}) == Nt.Flo.number(_, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}
  %float(a) : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}) == Nt.Flo.number(F32.Flo.is_two(o), o, _, Some{b}) : Maybe<&2, Nt.Number>}
  %float(b) : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}) == Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(Nt.Number.word{32n, a}), _) : Maybe<&2, Nt.Number>}
  {==}

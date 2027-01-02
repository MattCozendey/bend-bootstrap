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
import ../../Native/impl.bend as Nt
import ../../Native/proofs/calc.bend as Nc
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
import ../../../Shared/proofs/sized.bend as Zsized
import ../../../Shared/proofs/split.bend as Spl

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
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2143289344{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_nan{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_canon_if{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2147483647{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2139095041{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_canon{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_out{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_cat{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.pack_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_high{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_split{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.pack{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.inf{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.zero{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_if{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_is_zero{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_2{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_65536{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.offset{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.bias{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.emin{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_resize{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.dir_is_up{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_field{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.inf_field{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_bits{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_up{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.jam{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.shr_jam_step{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.shr_jam{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.lit_3{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_final{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round_wide{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.normalize_if{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_msb_go{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_msb{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.normalize{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.round{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.class_round{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_resize{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_diff{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_signed{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_align{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sum{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.add_class{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_push{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_top{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_is_ones{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_mag{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify_sign{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack_sign{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.unpack{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.classify{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.add{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_add{}:
      %Kt.some.inj(F32.Flo, F32.Flo.add{}, o, h) : {Def(F32.Flo.add{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.with_sign{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.width{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.neg{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sub{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_sub{}:
      %Kt.some.inj(F32.Flo, F32.Flo.sub{}, o, h) : {Def(F32.Flo.sub{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.real_mul{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.class_sign{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul_class{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.mul{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_mul{}:
      %Kt.some.inj(F32.Flo, F32.Flo.mul{}, o, h) : {Def(F32.Flo.mul{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.real_div_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_fin{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_shl{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod_rec{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sd_divmod{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_div{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div_class{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.div{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_div{}:
      %Kt.some.inj(F32.Flo, F32.Flo.div{}, o, h) : {Def(F32.Flo.div{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.real_sqrt_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.isqrt_step{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.isqrt{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_sqrt{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt_num{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt_class{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.sqrt{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_sqrt{}:
      %Kt.some.inj(F32.Flo, F32.Flo.sqrt{}, o, h) : {Def(F32.Flo.sqrt{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.lsb{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_integral_of{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.real_integral{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.integral_class{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.integral{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_floor{}:
      %Kt.some.inj(F32.Flo, F32.Flo.floor{}, o, h) : {Def(F32.Flo.floor{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.f32_ceil{}:
      %Kt.some.inj(F32.Flo, F32.Flo.ceil{}, o, h) : {Def(F32.Flo.ceil{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.f32_trunc{}:
      %Kt.some.inj(F32.Flo, F32.Flo.trunc{}, o, h) : {Def(F32.Flo.trunc{}) == Def(_) : Pm.Flt}
      {==}
    case Pm.Flt.convert_u{}:
      Kt.none.some(F32.Flo, {f == Def(o) : Pm.Flt}, o, h)
    case Pm.Flt.f32_convert{}:
      %Kt.some.inj(F32.Flo, F32.Flo.convert{}, o, h) : {Def(F32.Flo.convert{}) == Def(_) : Pm.Flt}
      {==}

# The calls
# ---------

def two(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(32n), +b: Word(32n), g: Kt.Yes(F32.Flo.is_two(o))) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))):
  match o:
    case F32.Flo.add{}:
      +t1 = F32.Float32.add(a, b)
      Pr.two(P(o), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, t1), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, t1), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, t1), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, t1),
        Po.f32_add(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sub{}:
      +t2 = F32.Float32.sub(a, b)
      Pr.two(P(o), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, t2), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, t2), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, t2), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, t2),
        Po.f32_sub(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.mul{}:
      +t3 = F32.Float32.mul(a, b)
      Pr.two(P(o), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, t3), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, t3), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, t3), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, t3),
        Po.f32_mul(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.div{}:
      +t4 = F32.Float32.div(a, b)
      Pr.two(P(o), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, b), Ps.T.word(32n, t4), D.K.word(32n, a), D.K.word(32n, b), D.K.word(32n, t4), Nu.val.word(32n, a), Nu.val.word(32n, b), Nu.val.word(32n, t4), Nu.dat.word(32n, a), Nu.dat.word(32n, b), Nu.dat.word(32n, t4),
        Po.f32_div(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sqrt{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))), g)
    case F32.Flo.floor{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))), g)
    case F32.Flo.ceil{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))), g)
    case F32.Flo.trunc{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))), g)
    case F32.Flo.convert{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.li(D.K.word(32n, b), Pr.nil())), D.K.word(32n, F32.Flo.run(o, a, b))), g)

def one(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(32n), g: Kt.No(F32.Flo.is_two(o))) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))):
  match o:
    case F32.Flo.add{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sub{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.mul{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.div{}:
      Kt.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(32n, a), Pr.nil()), D.K.word(32n, F32.Flo.run(o, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sqrt{}:
      +t1 = F32.Float32.sqrt(a)
      Pr.one(P(o), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, t1), D.K.word(32n, a), D.K.word(32n, t1), Nu.val.word(32n, a), Nu.val.word(32n, t1), Nu.dat.word(32n, a), Nu.dat.word(32n, t1),
        Po.f32_sqrt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.floor{}:
      +t2 = F32.Float32.floor(a)
      Pr.one(P(o), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, t2), D.K.word(32n, a), D.K.word(32n, t2), Nu.val.word(32n, a), Nu.val.word(32n, t2), Nu.dat.word(32n, a), Nu.dat.word(32n, t2),
        Po.f32_floor(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.ceil{}:
      +t3 = F32.Float32.ceil(a)
      Pr.one(P(o), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, t3), D.K.word(32n, a), D.K.word(32n, t3), Nu.val.word(32n, a), Nu.val.word(32n, t3), Nu.dat.word(32n, a), Nu.dat.word(32n, t3),
        Po.f32_ceil(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.trunc{}:
      +t4 = F32.Float32.trunc(a)
      Pr.one(P(o), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, t4), D.K.word(32n, a), D.K.word(32n, t4), Nu.val.word(32n, a), Nu.val.word(32n, t4), Nu.dat.word(32n, a), Nu.dat.word(32n, t4),
        Po.f32_trunc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.convert{}:
      +t5 = F32.Float32.convert(a)
      Pr.one(P(o), ds, k, kf, h, ns => {==}, Ps.T.word(32n, a), Ps.T.word(32n, t5), D.K.word(32n, a), D.K.word(32n, t5), Nu.val.word(32n, a), Nu.val.word(32n, t5), Nu.dat.word(32n, a), Nu.dat.word(32n, t5),
        Po.f32_convert(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(o), h), Bk.Quan.Q1{}, {==}, a))

# The numbers
# -----------

def float(+a: Word(32n)) -> {Nt.Number.float(Nt.Number.word{32n, a}) == Some{a} : Maybe<&2, Word(32n)>}:
  %Zsized.same(32n, a) : {Some{Sd.Word.resize(32n, 32n, a)} == Some{_} : Maybe<&2, Word(32n)>}
  {==}

def run(two: Bool, +o: F32.Flo, +a: Word(32n), +b: Word(32n), h: {F32.Flo.is_two(o) == two : Bool}) ->
  {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}) == Nt.Flo.number(two, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}:
  -t4: Nt.Number = Nt.Number.word{32n, b}
  +t2 = Nt.Number.float(Nt.Number.word{32n, a})
  -t1 = Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, t4)
  %h : {t1 == Nt.Flo.number(_, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}
  %float(a) : {t1 == Nt.Flo.number(F32.Flo.is_two(o), o, _, Some{b}) : Maybe<&2, Nt.Number>}
  %float(b) : {t1 == Nt.Flo.number(F32.Flo.is_two(o), o, t2, _) : Maybe<&2, Nt.Number>}
  Spl.bool(F32.Flo.is_two(o), two => (-t3 = Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{}); {Maybe.bind(&2, Nt.Arg.Of(t3), Nt.Number, Nt.Number.as(t3, t4), b2 => Nt.Flo.value(two, o, Nt.Number.word{32n, a}, b2)) == Nt.Flo.number(two, o, t2, Nt.Number.float(t4)) : Maybe<&2, Nt.Number>}), {==}, Spl.maybe(Word(32n), t2, x2 => {Nt.Flo.number(False{}, o, x2, None{}) == Nt.Flo.number(False{}, o, x2, Nt.Number.float(t4)) : Maybe<&2, Nt.Number>}, {==}, _ => {==}))

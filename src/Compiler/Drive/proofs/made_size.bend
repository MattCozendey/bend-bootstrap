# Drive: the arguments of a def that is arithmetic
# ================================================
#
# Build says that a def is the arithmetic of the kinds ts. Then it has one or two arguments,
# as many as ts, and they are live.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/fwd.bend as Fw
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/proofs/good.bend as G
import ../../Build/impl.bend as Bd
import ../../Face/impl.bend as Fc
import ./den.bend as D
import ./call_defs.bend as Df
import ./call_prim.bend as Pr
import ./call_arith.bend as Ar
import ../../../Shared/f32.bend as F32
import ./call_flo.bend as Cf
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def Size.fits(ds: List<&2, Bool>, ts: List<&2, Nt.Num>) -> Bool:
  match ds ts:
    case Con{False{}, Nil{}} Con{_, Nil{}}:
      True{}
    case Con{False{}, Con{False{}, Nil{}}} Con{_, Con{_, Nil{}}}:
      True{}
    case _ _:
      False{}

# ds: the arguments of a def that is the arithmetic a, if any
def Size.ok(ds: List<&2, Bool>, a: Maybe<&2, Fc.Arith>) -> Bool:
  match a:
    case Some{Fc.Arith{ts, _}}:
      Size.fits(ds, ts)
    case _:
      True{}

# LEMMA: the arguments of an arithmetic def
def size(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> K1.Yes(Size.ok(Fc.Info.args(Some{i}), Some{a})):
  -t5 = K1.Yes(Size.ok(Fc.Info.args(Some{i}), Some{a}))
  +t1 = Te.name.ren(k)
  {\{Df.Found.none: _ => g => Df.info.no(t5, i, (%g : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)); \{Df.Found.def: +v => b => _ => g => (-t3 = Fc.Def.args(Nv.Term.is_fun(v), v); (+j = Df.info(ds, k, v); +ij = {Df.info.inj(j, i, (%g : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)) : {j == i : Fc.Info}}; +hp = {Ar.prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Ar.Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Ar.Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Ar.Prim.is(ds, k, a)}; %ij : K1.Yes(Size.ok(Fc.Info.args(Some{_}), Some{a})); {\{Tuple: +p => \{Tuple: hp2 => ha2 => (%ha2 : K1.Yes(Size.ok(t3, _)); {\{Tuple: ok => \{Tuple: +ns => hb => (+t4 = G.tm(p, Con{t1, ns}); (+t2 = Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), t4); (%Fw.some.inj(t2, v, (%hb : {_ == Some{v} : Maybe<Bk.Term>}; b)) : K1.Yes(Size.ok(Fc.Def.args(Nv.Term.is_fun(_), _), Fc.Arith.of(p))); %Equal.sym(List<&2, Bool>, Fc.Def.args(Nv.Term.is_fun(t2), t2), Fc.Def.args(Nv.Term.is_fun(t4), t4), Pr.args.ren(Pm.Px.ren(Pm.Px.of(k)), ok, t4)) : K1.Yes(Size.ok(_, Fc.Arith.of(p))); {\{Pm.Prim.flt: +f2 => By.maybe.of(F32.Flo, Fc.Flt.flo(f2), m => K1.Yes(Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f2}, Con{t1, ns})), G.tm(Pm.Prim.flt{f2}, Con{t1, ns})), Fc.Arith.flo(m))), hm => {==}, +o => hm => (%Equal.sym(Pm.Flt, f2, Cf.Def(o), Cf.def.is(f2, o, hm)) : K1.Yes(Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, Con{t1, ns})), G.tm(Pm.Prim.flt{_}, Con{t1, ns})), Fc.Arith.flo(Some{o}))); {\{F32.Flo.add: {==}; \{F32.Flo.sub: {==}; \{F32.Flo.mul: {==}; \{F32.Flo.div: {==}; \{F32.Flo.sqrt: {==}; \{F32.Flo.floor: {==}; \{F32.Flo.ceil: {==}; \{F32.Flo.trunc: {==}; \{F32.Flo.convert: {==}; \{}}}}}}}}}} : @o2: F32.Flo -> K1.Yes(Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Cf.P(o2), Con{t1, ns})), G.tm(Cf.P(o2), Con{t1, ns})), Fc.Arith.flo(Some{o2})))}(o))); \{Pm.Prim.nat_add: {==}; \{Pm.Prim.nat_sub: {==}; \{Pm.Prim.nat_mul: {==}; \{Pm.Prim.nat_double: {==}; \{Pm.Prim.nat_cmp: {==}; \{Pm.Prim.nat_is_eq: {==}; \{Pm.Prim.nat_is_ne: {==}; \{Pm.Prim.nat_is_lt: {==}; \{Pm.Prim.nat_is_le: {==}; \{Pm.Prim.nat_is_gt: {==}; \{Pm.Prim.nat_is_ge: {==}; \{Pm.Prim.nat_min: {==}; \{Pm.Prim.nat_max: {==}; \{Pm.Prim.word_cmp: {==}; \{Pm.Prim.word_to_nat: {==}; \{Pm.Prim.u32_add: {==}; \{Pm.Prim.u32_sub: {==}; \{Pm.Prim.u32_mul: {==}; \{Pm.Prim.u32_and: {==}; \{Pm.Prim.u32_or: {==}; \{Pm.Prim.u32_xor: {==}; \{Pm.Prim.u32_not: {==}; \{Pm.Prim.u32_inc: {==}; \{Pm.Prim.u32_shl: {==}; \{Pm.Prim.u32_shr: {==}; \{Pm.Prim.u32_shln: {==}; \{Pm.Prim.u32_shrn: {==}; \{Pm.Prim.u32_cmp: {==}; \{Pm.Prim.u32_is_eq: {==}; \{Pm.Prim.u32_is_ne: {==}; \{Pm.Prim.u32_is_lt: {==}; \{Pm.Prim.u32_is_le: {==}; \{Pm.Prim.u32_is_gt: {==}; \{Pm.Prim.u32_is_ge: {==}; \{Pm.Prim.u32_is_zero: {==}; \{Pm.Prim.u32_min: {==}; \{Pm.Prim.u32_max: {==}; \{Pm.Prim.u32_to_nat: {==}; \{Pm.Prim.u32_popcount: {==}; \{Pm.Prim.u32_ctz: {==}; \{Pm.Prim.u32_log2: {==}; \{Pm.Prim.u32_from_nat: {==}; \{Pm.Prim.byte_is_eq: {==}; \{Pm.Prim.byte_from_u32: {==}; \{Pm.Prim.byte_to_u32: {==}; \{Pm.Prim.bool_not: {==}; \{Pm.Prim.bool_and: {==}; \{Pm.Prim.bool_or: {==}; \{Pm.Prim.bool_xor: {==}; \{Pm.Prim.bool_cmp: {==}; \{Pm.Prim.bool_full_add: {==}; \{Pm.Prim.bool_pick: {==}; \{Pm.Prim.cmp_is_eq: {==}; \{Pm.Prim.cmp_is_lt: {==}; \{Pm.Prim.cmp_is_le: {==}; \{Pm.Prim.cmp_is_gt: {==}; \{Pm.Prim.cmp_is_ge: {==}; \{Pm.Prim.word_zero: {==}; \{Pm.Prim.word_not: {==}; \{Pm.Prim.word_and: {==}; \{Pm.Prim.word_or: {==}; \{Pm.Prim.word_xor: {==}; \{Pm.Prim.word_shl_put: {==}; \{Pm.Prim.word_shl: {==}; \{Pm.Prim.word_shr_pad: {==}; \{Pm.Prim.word_shr: {==}; \{Pm.Prim.word_cmp_fin: {==}; \{Pm.Prim.word_inc: {==}; \{Pm.Prim.word_adc: {==}; \{Pm.Prim.word_add: {==}; \{Pm.Prim.word_sub: {==}; \{Pm.Prim.word_mul_go: {==}; \{Pm.Prim.word_mul: {==}; \{Pm.Prim.word_low: {==}; \{Pm.Prim.word_pad: {==}; \{Pm.Prim.u32_lit0: {==}; \{Pm.Prim.u32_lit1: {==}; \{Pm.Prim.u32_lit_5: {==}; \{Pm.Prim.u32_lit_3: {==}; \{Pm.Prim.u32_lit_f: {==}; \{Pm.Prim.u32_lit_01: {==}; \{Pm.Prim.bool_to_u32: {==}; \{Pm.Prim.u32_log2_go: {==}; \{Pm.Prim.word_shl_out_con: {==}; \{Pm.Prim.word_shl_out: {==}; \{Pm.Prim.u32_divmod_go_fin: {==}; \{Pm.Prim.u32_divmod_go_shl: {==}; \{Pm.Prim.u32_divmod_go_rec: {==}; \{Pm.Prim.u32_divmod_go: {==}; \{Pm.Prim.u32_div_fin: {==}; \{Pm.Prim.u32_div_if: {==}; \{Pm.Prim.u32_div: {==}; \{Pm.Prim.u32_mod_fin: {==}; \{Pm.Prim.u32_mod_if: {==}; \{Pm.Prim.u32_mod: {==}; \{Pm.Prim.nat_divmod_go: {==}; \{Pm.Prim.nat_divmod: {==}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Pm.Prim -> K1.Yes(Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(p2, Con{t1, ns})), G.tm(p2, Con{t1, ns})), Fc.Arith.of(p2)))}(p)))); \{}}; \{}} : @h2: Pr.Has(ds, k, p) -> K1.Yes(Size.ok(t3, Fc.Arith.of(p)))}(Pr.has(ds, k, p, hp2))); \{}}; \{}} : @h3: Ar.Prim.is(ds, k, a) -> K1.Yes(Size.ok(t3, Some{a}))}(hp))); \{}}} : @f3: Df.Found<ds, k> -> t5}(Df.found(ds, k))

# so there are two shapes
def size.use(ds: List<&2, Bool>, ts: List<&2, Nt.Num>, -G: List<&2, Bool> -> List<&2, Nt.Num> -> Type, h: K1.Yes(Size.fits(ds, ts)), one: @+t: Nt.Num -> G([False{}], [t]), two: @+t: Nt.Num -> @+u: Nt.Num -> G([False{}, False{}], [t, u])) -> G(ds, ts):
  match ds ts:
    case Nil{} Nil{}:
      K1.ff(G(ds, ds), h)
    case Nil{} Con{+t, Nil{}}:
      K1.ff(G(ds, [t]), h)
    case Nil{} Con{+t, Con{+u, Nil{}}}:
      K1.ff(G(ds, [t, u]), h)
    case Nil{} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G(ds, ts), h)
    case Con{True{}, _} Nil{}:
      K1.ff(G(ds, ts), h)
    case Con{True{}, _} Con{+t, Nil{}}:
      K1.ff(G(ds, [t]), h)
    case Con{True{}, _} Con{+t, Con{+u, Nil{}}}:
      K1.ff(G(ds, [t, u]), h)
    case Con{True{}, _} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G(ds, ts), h)
    case Con{False{}, Nil{}} Nil{}:
      K1.ff(G([False{}], ts), h)
    case Con{False{}, Nil{}} Con{+t, Nil{}}:
      one(t)
    case Con{False{}, Nil{}} Con{+t, Con{+u, Nil{}}}:
      K1.ff(G([False{}], [t, u]), h)
    case Con{False{}, Nil{}} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G([False{}], ts), h)
    case Con{False{}, Con{True{}, _}} Nil{}:
      K1.ff(G(ds, ts), h)
    case Con{False{}, Con{True{}, _}} Con{+t, Nil{}}:
      K1.ff(G(ds, [t]), h)
    case Con{False{}, Con{True{}, _}} Con{+t, Con{+u, Nil{}}}:
      K1.ff(G(ds, [t, u]), h)
    case Con{False{}, Con{True{}, _}} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G(ds, ts), h)
    case Con{False{}, Con{False{}, Nil{}}} Nil{}:
      K1.ff(G([False{}, False{}], ts), h)
    case Con{False{}, Con{False{}, Nil{}}} Con{+t, Nil{}}:
      K1.ff(G([False{}, False{}], [t]), h)
    case Con{False{}, Con{False{}, Nil{}}} Con{+t, Con{+u, Nil{}}}:
      two(t, u)
    case Con{False{}, Con{False{}, Nil{}}} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G([False{}, False{}], ts), h)
    case Con{False{}, Con{False{}, Con{_, _}}} Nil{}:
      K1.ff(G(ds, ts), h)
    case Con{False{}, Con{False{}, Con{_, _}}} Con{+t, Nil{}}:
      K1.ff(G(ds, [t]), h)
    case Con{False{}, Con{False{}, Con{_, _}}} Con{+t, Con{+u, Nil{}}}:
      K1.ff(G(ds, [t, u]), h)
    case Con{False{}, Con{False{}, Con{_, _}}} Con{_, Con{_, Con{_, _}}}:
      K1.ff(G(ds, ts), h)

# Drive: the arguments of a def that is arithmetic
# ================================================
#
# Build says that a def is the arithmetic of the kinds ts. Then it has one or two arguments,
# as many as ts, and they are live.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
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

def flo.size(o: F32.Flo, -ns: List<&2, List<&2, Word(8n)>>) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Cf.P(o), ns)), G.tm(Cf.P(o), ns)), Fc.Arith.flo(Some{o})) == True{} : Bool}:
  match o:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def flt.size(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, -ns: List<&2, List<&2, Word(8n)>>, hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns)), Fc.Arith.flo(m)) == True{} : Bool}:
  match m:
    case Some{+o}:
      %Equal.sym(Pm.Flt, f, Cf.Def(o), Cf.def.is(f, o, hm)) : {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, ns)), G.tm(Pm.Prim.flt{_}, ns)), Fc.Arith.flo(Some{o})) == True{} : Bool}
      flo.size(o, ns)
    case None{}:
      {==}

# each primitive has the right ones
def all.size(p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns)), Fc.Arith.of(p)) == True{} : Bool}:
  match p:
    case Pm.Prim.flt{+f}:
      flt.size(Fc.Flt.flo(f), f, ns, {==})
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
    case Pm.Prim.u32_popcount{}:
      {==}
    case Pm.Prim.u32_ctz{}:
      {==}
    case Pm.Prim.u32_log2{}:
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

def size.has(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +p: Pm.Prim, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, h: Pr.Has(ds, k, p)) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(v), v), Fc.Arith.of(p)) == True{} : Bool}:
  (+ok, e) = h
  (+ns, hb) = e
  %Fw.some.inj(Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), v, Equal.trans(Maybe<Bk.Term>, Some{Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))}, Gh.bod(El.Book.get(ds, k)), Some{v}, Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))}, hb), b)) :
    {Size.ok(Fc.Def.args(Nv.Term.is_fun(_), _), Fc.Arith.of(p)) == True{} : Bool}
  %Equal.sym(List<&2, Bool>, Fc.Def.args(Nv.Term.is_fun(Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))), Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))), Fc.Def.args(Nv.Term.is_fun(G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), Pr.args.ren(Pm.Px.ren(Pm.Px.of(k)), ok, G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))) : {Size.ok(_, Fc.Arith.of(p)) == True{} : Bool}
  all.size(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})

def size.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +a: Fc.Arith, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, h: Ar.Prim.is(ds, k, a)) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(v), v), Some{a}) == True{} : Bool}:
  (+p, +hp, ha) = h
  %ha : {Size.ok(Fc.Def.args(Nv.Term.is_fun(v), v), _) == True{} : Bool}
  size.has(ds, k, v, p, b, Pr.has(ds, k, p, hp))

def size.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, f: Df.Found<ds, k>) -> {Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}:
  match f:
    case Df.Found.none{_, g}:
      Df.info.no({Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g), h))
    case Df.Found.def{+v, +b, _, g}:
      +j = Df.info(ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, g), h)) : {j == i : Fc.Info}}
      +hp = {Ar.prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Ar.Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Ar.Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Ar.Prim.is(ds, k, a)}
      %ij : {Size.ok(Fc.Info.args(Some{_}), Some{a}) == True{} : Bool}
      size.of(ds, k, v, a, b, hp)

# LEMMA: the arguments of an arithmetic def
def size(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> {Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}:
  size.found(ds, k, i, h, a, ha, Df.found(ds, k))

# so there are two shapes
def size.use(ds: List<&2, Bool>, ts: List<&2, Nt.Num>, -G: List<&2, Bool> -> List<&2, Nt.Num> -> Type, h: {Size.fits(ds, ts) == True{} : Bool}, one: @+t: Nt.Num -> G([False{}], [t]), two: @+t: Nt.Num -> @+u: Nt.Num -> G([False{}, False{}], [t, u])) -> G(ds, ts):
  match ds ts:
    case Nil{} Nil{}:
      K.ff(G(Nil{}, Nil{}), h)
    case Nil{} Con{+t, Nil{}}:
      K.ff(G(Nil{}, [t]), h)
    case Nil{} Con{+t, Con{+u, Nil{}}}:
      K.ff(G(Nil{}, [t, u]), h)
    case Nil{} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G(Nil{}, Con{t, Con{u, Con{v, q}}}), h)
    case Con{True{}, +r} Nil{}:
      K.ff(G(Con{True{}, r}, Nil{}), h)
    case Con{True{}, +r} Con{+t, Nil{}}:
      K.ff(G(Con{True{}, r}, [t]), h)
    case Con{True{}, +r} Con{+t, Con{+u, Nil{}}}:
      K.ff(G(Con{True{}, r}, [t, u]), h)
    case Con{True{}, +r} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G(Con{True{}, r}, Con{t, Con{u, Con{v, q}}}), h)
    case Con{False{}, Nil{}} Nil{}:
      K.ff(G([False{}], Nil{}), h)
    case Con{False{}, Nil{}} Con{+t, Nil{}}:
      one(t)
    case Con{False{}, Nil{}} Con{+t, Con{+u, Nil{}}}:
      K.ff(G([False{}], [t, u]), h)
    case Con{False{}, Nil{}} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G([False{}], Con{t, Con{u, Con{v, q}}}), h)
    case Con{False{}, Con{True{}, +r}} Nil{}:
      K.ff(G(Con{False{}, Con{True{}, r}}, Nil{}), h)
    case Con{False{}, Con{True{}, +r}} Con{+t, Nil{}}:
      K.ff(G(Con{False{}, Con{True{}, r}}, [t]), h)
    case Con{False{}, Con{True{}, +r}} Con{+t, Con{+u, Nil{}}}:
      K.ff(G(Con{False{}, Con{True{}, r}}, [t, u]), h)
    case Con{False{}, Con{True{}, +r}} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G(Con{False{}, Con{True{}, r}}, Con{t, Con{u, Con{v, q}}}), h)
    case Con{False{}, Con{False{}, Nil{}}} Nil{}:
      K.ff(G([False{}, False{}], Nil{}), h)
    case Con{False{}, Con{False{}, Nil{}}} Con{+t, Nil{}}:
      K.ff(G([False{}, False{}], [t]), h)
    case Con{False{}, Con{False{}, Nil{}}} Con{+t, Con{+u, Nil{}}}:
      two(t, u)
    case Con{False{}, Con{False{}, Nil{}}} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G([False{}, False{}], Con{t, Con{u, Con{v, q}}}), h)
    case Con{False{}, Con{False{}, Con{+d, +r}}} Nil{}:
      K.ff(G(Con{False{}, Con{False{}, Con{d, r}}}, Nil{}), h)
    case Con{False{}, Con{False{}, Con{+d, +r}}} Con{+t, Nil{}}:
      K.ff(G(Con{False{}, Con{False{}, Con{d, r}}}, [t]), h)
    case Con{False{}, Con{False{}, Con{+d, +r}}} Con{+t, Con{+u, Nil{}}}:
      K.ff(G(Con{False{}, Con{False{}, Con{d, r}}}, [t, u]), h)
    case Con{False{}, Con{False{}, Con{+d, +r}}} Con{+t, Con{+u, Con{+v, +q}}}:
      K.ff(G(Con{False{}, Con{False{}, Con{d, r}}}, Con{t, Con{u, Con{v, q}}}), h)

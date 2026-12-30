# Drive: the arguments of a def that is arithmetic
# ================================================
#
# Build says that a def is the arithmetic of the kinds ts. Then it has one or two arguments,
# as many as ts, and they are live.

import Base
import ../../shared.bend as Cfg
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
import ../../Prims/proofs/view_prim.bend as Vp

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
    case F32.Flo.add{}: {==}
    case F32.Flo.sub{}: {==}
    case F32.Flo.mul{}: {==}
    case F32.Flo.div{}: {==}
    case F32.Flo.sqrt{}: {==}
    case F32.Flo.floor{}: {==}
    case F32.Flo.ceil{}: {==}
    case F32.Flo.trunc{}: {==}
    case F32.Flo.convert{}: {==}

def flt.size(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, -ns: List<&2, List<&2, Word(8n)>>, hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns)), Fc.Arith.flo(m)) == True{} : Bool}:
  match m:
    case Some{+o}:
      %Equal.sym(Pm.Flt, f, Cf.Def(o), Cf.def.is(f, o, hm)) : {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, ns)), G.tm(Pm.Prim.flt{_}, ns)), Fc.Arith.flo(Some{o})) == True{} : Bool}
      flo.size(o, ns)
    case None{}:
      {==}

# each primitive has the right ones
def all.size(p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>) -> {Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns)), Fc.Arith.of(p)) == True{} : Bool}:
  Vp.prim.at(True{}, False{}, False{}, Bool, p,
    q => Size.ok(Fc.Def.args(Nv.Term.is_fun(G.tm(q, ns)), G.tm(q, ns)), Fc.Arith.of(q)),
    _ => True{}, _ => r => {r == True{} : Bool},
    _ => {==}, {==}, f => flt.size(Fc.Flt.flo(f), f, ns, {==}), Unit{}, Unit{})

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

def size.found(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, f: Df.Found<ds, k>) -> {Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}:
  match f:
    case Df.Found.none{_, g}:
      Df.info.no({Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), None{}, Df.info.lookup(~limits, ds, k, None{}, g)), h))
    case Df.Found.def{+v, +b, _, g}:
      +j = Df.info(~limits, ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{j}, Df.info.lookup(~limits, ds, k, Some{Df.core(k, v)}, g)), h)) : {j == i : Fc.Info}}
      +hp = {Ar.prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Ar.Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Ar.Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Ar.Prim.is(ds, k, a)}
      %ij : {Size.ok(Fc.Info.args(Some{_}), Some{a}) == True{} : Bool}
      size.of(ds, k, v, a, b, hp)

# LEMMA: the arguments of an arithmetic def
def size(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> {Size.ok(Fc.Info.args(Some{i}), Some{a}) == True{} : Bool}:
  size.found(~limits, ds, k, i, h, a, ha, Df.found(ds, k))

# so there are two shapes
def size.use(ds: List<&2, Bool>, ts: List<&2, Nt.Num>, -G: List<&2, Bool> -> List<&2, Nt.Num> -> Type, h: {Size.fits(ds, ts) == True{} : Bool}, one: @+t: Nt.Num -> G([False{}], [t]), two: @+t: Nt.Num -> @+u: Nt.Num -> G([False{}, False{}], [t, u])) -> G(ds, ts):
  match ds:
    case Con{False{}, Nil{}}:
      match ts:
        case Con{+t, Nil{}}: one(t)
        case Nil{}: K.ff(G([False{}], Nil{}), h)
        case Con{+t, Con{+u, +r}}: K.ff(G([False{}], Con{t, Con{u, r}}), h)
    case Con{False{}, Con{False{}, Nil{}}}:
      match ts:
        case Con{+t, Con{+u, Nil{}}}: two(t, u)
        case Nil{}: K.ff(G([False{}, False{}], Nil{}), h)
        case Con{+t, Nil{}}: K.ff(G([False{}, False{}], [t]), h)
        case Con{+t, Con{+u, Con{+v, +q}}}: K.ff(G([False{}, False{}], Con{t, Con{u, Con{v, q}}}), h)
    case Nil{}:
      K.ff(G(Nil{}, ts), h)
    case Con{True{}, +r}:
      K.ff(G(Con{True{}, r}, ts), h)
    case Con{False{}, Con{True{}, +r}}:
      K.ff(G(Con{False{}, Con{True{}, r}}, ts), h)
    case Con{False{}, Con{False{}, Con{+d, +r}}}:
      K.ff(G(Con{False{}, Con{False{}, Con{d, r}}}, ts), h)

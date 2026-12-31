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
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Prims/proofs/ids.bend as I
import ../../Prims/proofs/fl_ops.bend as Po
import ../../Build/impl.bend as Bd
import ../../Build/proofs/prims.bend as Bp
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/kit.bend as Kt
import ./den.bend as D
import ./call_num.bend as Nu
import ./call_prim.bend as Pr
import ../../../Shared/proofs/nums.bend as Nms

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

# On every primitive mapped to a Float32 operation, the reverse mapping
# preserves its ID. The finite table in ids proves that IDs are unique.
def roundtrip(f: Pm.Flt, op: Maybe<&2, F32.Flo>) -> Bool:
  match op:
    case None{}:
      True{}
    case Some{o}:
      Nat.is_eq(Pm.Prim.id(P(o)), Pm.Prim.id(Pm.Prim.flt{f}))

def mapped(p: Pm.Prim) -> Bool:
  match p:
    case Pm.Prim.flt{+f}:
      roundtrip(f, Fc.Flt.flo(f))
    case _:
      True{}

def mapped.eq(+f: Pm.Flt, +o: F32.Flo, h: {Fc.Flt.flo(f) == Some{o} : Maybe<&2, F32.Flo>}) ->
    {P(o) == Pm.Prim.flt{f} : Pm.Prim}:
  same = {(%h : {roundtrip(f, _) == True{} : Bool}; I.prim.all(+p => mapped(p), Pm.Prim.flt{f}, {==}, {==})) :
    {roundtrip(f, Some{o}) == True{} : Bool}}
  I.id.inj(P(o), Pm.Prim.flt{f}, Kt.eq.nat(Pm.Prim.id(P(o)), Pm.Prim.id(Pm.Prim.flt{f}), same))

def IsDef(-o: F32.Flo, p: Pm.Prim) -> Data:
  match p:
    case Pm.Prim.flt{f}:
      {f == Def(o) : Pm.Flt}
    case _:
      Empty

def def.is(f: Pm.Flt, +o: F32.Flo, h: {Fc.Flt.flo(f) == Some{o} : Maybe<&2, F32.Flo>}) -> {f == Def(o) : Pm.Flt}:
  %mapped.eq(f, o, h) : IsDef(o, _)
  {==}

# The calls
# ---------

def two(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(Nms.n32()), +b: Word(Nms.n32()), g: {F32.Flo.is_two(o) == True{} : Bool}) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(o, a, b))):
  match o:
    case F32.Flo.add{}:
      Pr.two(P(F32.Flo.add{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), b), Ps.T.word(Nms.n32(), F32.Float32.add(a, b)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), b), D.K.word(Nms.n32(), F32.Float32.add(a, b)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), b), Nu.val.word(Nms.n32(), F32.Float32.add(a, b)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), b), Nu.dat.word(Nms.n32(), F32.Float32.add(a, b)),
        Po.f32_add()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.add{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sub{}:
      Pr.two(P(F32.Flo.sub{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), b), Ps.T.word(Nms.n32(), F32.Float32.sub(a, b)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), b), D.K.word(Nms.n32(), F32.Float32.sub(a, b)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), b), Nu.val.word(Nms.n32(), F32.Float32.sub(a, b)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), b), Nu.dat.word(Nms.n32(), F32.Float32.sub(a, b)),
        Po.f32_sub()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.sub{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.mul{}:
      Pr.two(P(F32.Flo.mul{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), b), Ps.T.word(Nms.n32(), F32.Float32.mul(a, b)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), b), D.K.word(Nms.n32(), F32.Float32.mul(a, b)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), b), Nu.val.word(Nms.n32(), F32.Float32.mul(a, b)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), b), Nu.dat.word(Nms.n32(), F32.Float32.mul(a, b)),
        Po.f32_mul()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.mul{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.div{}:
      Pr.two(P(F32.Flo.div{}), ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), b), Ps.T.word(Nms.n32(), F32.Float32.div(a, b)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), b), D.K.word(Nms.n32(), F32.Float32.div(a, b)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), b), Nu.val.word(Nms.n32(), F32.Float32.div(a, b)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), b), Nu.dat.word(Nms.n32(), F32.Float32.div(a, b)),
        Po.f32_div()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.div{}), h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))
    case F32.Flo.sqrt{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.sqrt{}, a, b))), g)
    case F32.Flo.floor{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.floor{}, a, b))), g)
    case F32.Flo.ceil{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.ceil{}, a, b))), g)
    case F32.Flo.trunc{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.trunc{}, a, b))), g)
    case F32.Flo.convert{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.li(D.K.word(Nms.n32(), b), Pr.nil())), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.convert{}, a, b))), g)

def one(o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, P(o)), +a: Word(Nms.n32()), g: {F32.Flo.is_two(o) == False{} : Bool}) ->
  Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.nil()), D.K.word(Nms.n32(), F32.Flo.run(o, a, a))):
  match o:
    case F32.Flo.add{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.nil()), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.add{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sub{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.nil()), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.sub{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.mul{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.nil()), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.mul{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.div{}:
      K.ff(Pr.Calls(ds, k, kf, Pr.li(D.K.word(Nms.n32(), a), Pr.nil()), D.K.word(Nms.n32(), F32.Flo.run(F32.Flo.div{}, a, a))), Equal.sym(Bool, True{}, False{}, g))
    case F32.Flo.sqrt{}:
      Pr.one(P(F32.Flo.sqrt{}), ds, k, kf, h, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), F32.Float32.sqrt(a)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), F32.Float32.sqrt(a)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), F32.Float32.sqrt(a)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), F32.Float32.sqrt(a)),
        Po.f32_sqrt()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.sqrt{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.floor{}:
      Pr.one(P(F32.Flo.floor{}), ds, k, kf, h, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), F32.Float32.floor(a)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), F32.Float32.floor(a)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), F32.Float32.floor(a)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), F32.Float32.floor(a)),
        Po.f32_floor()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.floor{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.ceil{}:
      Pr.one(P(F32.Flo.ceil{}), ds, k, kf, h, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), F32.Float32.ceil(a)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), F32.Float32.ceil(a)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), F32.Float32.ceil(a)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), F32.Float32.ceil(a)),
        Po.f32_ceil()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.ceil{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.trunc{}:
      Pr.one(P(F32.Flo.trunc{}), ds, k, kf, h, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), F32.Float32.trunc(a)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), F32.Float32.trunc(a)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), F32.Float32.trunc(a)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), F32.Float32.trunc(a)),
        Po.f32_trunc()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.trunc{}), h), Bk.Quan.Q1{}, {==}, a))
    case F32.Flo.convert{}:
      Pr.one(P(F32.Flo.convert{}), ds, k, kf, h, ns => {==}, Ps.T.word(Nms.n32(), a), Ps.T.word(Nms.n32(), F32.Float32.convert(a)), D.K.word(Nms.n32(), a), D.K.word(Nms.n32(), F32.Float32.convert(a)), Nu.val.word(Nms.n32(), a), Nu.val.word(Nms.n32(), F32.Float32.convert(a)), Nu.dat.word(Nms.n32(), a), Nu.dat.word(Nms.n32(), F32.Float32.convert(a)),
        Po.f32_convert()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, P(F32.Flo.convert{}), h), Bk.Quan.Q1{}, {==}, a))

# The numbers
# -----------

def whole(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Sd.Word.resize(p, p, t), t, whole(p, t))

def float(+a: Word(Nms.n32())) -> {Nt.Number.float(Nt.Number.word{Nms.n32(), a}) == Some{a} : Maybe<&2, Word(Nms.n32())>}:
  Equal.cong(Word(Nms.n32()), Maybe<&2, Word(Nms.n32())>, x => Some{x}, Sd.Word.resize(Nms.n32(), Nms.n32(), a), a, whole(Nms.n32(), a))

def run(two: Bool, +o: F32.Flo, +a: Word(Nms.n32()), +b: Word(Nms.n32()), h: {F32.Flo.is_two(o) == two : Bool}) ->
  {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), a}, Nt.Number.word{Nms.n32(), b}) == Nt.Flo.number(two, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}:
  %h : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), a}, Nt.Number.word{Nms.n32(), b}) == Nt.Flo.number(_, o, Some{a}, Some{b}) : Maybe<&2, Nt.Number>}
  %float(a) : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), a}, Nt.Number.word{Nms.n32(), b}) == Nt.Flo.number(F32.Flo.is_two(o), o, _, Some{b}) : Maybe<&2, Nt.Number>}
  %float(b) : {Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), a}, Nt.Number.word{Nms.n32(), b}) == Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(Nt.Number.word{Nms.n32(), a}), _) : Maybe<&2, Nt.Number>}
  {==}

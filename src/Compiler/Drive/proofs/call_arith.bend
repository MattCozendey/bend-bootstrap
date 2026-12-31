# Calls: the defs that are arithmetic
# ===================================
#
# Build says of the def k that it is the arithmetic a. Then its arguments are live
# (arith.live), and K's call of k on numbers of the kinds that a asks for gives the value
# that the optimizer computes, to any frames (arith).

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/ghost.bend as Gh
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Prims/proofs/good.bend as G
import ../../Build/impl.bend as Bd
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/word.bend as W
import ./den.bend as D
import ../../Naive/proofs/fwd.bend as Fw
import ./val_num.bend as Vn
import ./call_defs.bend as Df
import ./call_num.bend as Nu
import ./call_prim.bend as Pr
import ../../../Shared/f32.bend as F32
import ./call_flo.bend as Cf
import ../../Prims/proofs/view_prim.bend as Vp
import ../../../Shared/proofs/nums.bend as Nms

# Numbers of a kind
# -----------------

def one(xs: List<&2, Nt.Number>, +t: Nt.Num, +h: {Nu.Kinds([t], xs) == True{} : Bool}, -G: List<&2, Nt.Number> -> Type, f: @+x: Nt.Number -> Vn.Of(x, t) -> G([x])) -> G(xs):
  match xs:
    case Nil{}:
      K.ff(G(Nil{}), h)
    case Con{+x, Nil{}}:
      f(x, K.and.l(Nt.Num.is_eq(Nt.Num.of(x), t), True{}, h))
    case Con{+x, Con{+y, +r}}:
      K.ff(G(Con{x, Con{y, r}}), K.and.r(Nt.Num.is_eq(Nt.Num.of(x), t), False{}, h))

def two(xs: List<&2, Nt.Number>, +t: Nt.Num, +u: Nt.Num, +h: {Nu.Kinds([t, u], xs) == True{} : Bool}, -G: List<&2, Nt.Number> -> Type, f: @+x: Nt.Number -> @+y: Nt.Number -> Vn.Of(x, t) -> Vn.Of(y, u) -> G([x, y])) -> G(xs):
  match xs:
    case Nil{}:
      K.ff(G(Nil{}), h)
    case Con{+x, +ys}:
      one(ys, u, K.and.r(Nt.Num.is_eq(Nt.Num.of(x), t), Nu.Kinds([u], ys), h), zs => G(Con{x, zs}), y => hy => f(x, y, K.and.l(Nt.Num.is_eq(Nt.Num.of(x), t), Nu.Kinds([u], ys), h), hy))

# The call
# --------

# the numbers xs as live arguments
def lives(xs: List<&2, Nt.Number>) -> Cd.Val:
  match xs:
    case Nil{}:
      Cd.Val.nil{}
    case Con{x, rest}:
      Pr.li(D.K.num(x), lives(rest))

# K gives for the call of k on the numbers xs what the arithmetic a gives
def Ok(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, a: Fc.Arith, +xs: List<&2, Nt.Number>) -> Data:
  Sigma<&2, &2, Cd.Val, v => K.P2({Nu.Arith.val(a, xs) == Some{v} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, kf, lives(xs), v))>

# Combinators for primitives by argument signature
# ------------------------------------------------

def use.arith(+a0: Fc.Arith, +a: Fc.Arith, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: List<&2, Nt.Number>,
  ha: {Some{a0} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: {Nu.Arith.fits(a0, xs) == True{} : Bool} -> Ok(ds, k, kf, a0, xs)) -> Ok(ds, k, kf, a, xs):
  +e = {Sk.some.inj(Fc.Arith, a0, a, ha) : {a0 == a : Fc.Arith}}
  %e : Ok(ds, k, kf, _, xs)
  f((%Equal.sym(Fc.Arith, a0, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx))

def nat2(+d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: Nat -> @+y: Nat -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], d}, [Nt.Number.nat{x}, Nt.Number.nat{y}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => two(xs, Nt.Num.nat{}, Nt.Num.nat{}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, a0, [z, y]), n1 => Vn.nat.use(y, gy, z => Ok(ds, k, kf, a0, [Nt.Number.nat{n1}, z]), n2 => f(n1, n2)))))

def nat1(+d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.nat{}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: Nat -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], d}, [Nt.Number.nat{x}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.nat{}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => one(xs, Nt.Num.nat{}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => gx => Vn.nat.use(x, gx, z => Ok(ds, k, kf, a0, [z]), n1 => f(n1))))

def u32_two(+d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: U32 -> @+y: U32 -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], d}, [Nt.Number.u32{x}, Nt.Number.u32{y}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => two(xs, Nt.Num.u32{}, Nt.Num.u32{}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, a0, [z, y]), n1 => Vn.u32.use(y, gy, z => Ok(ds, k, kf, a0, [Nt.Number.u32{U32{n1}}, z]), n2 => f(U32{n1}, U32{n2})))))

def u32_one(+d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.u32{}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: Word(Nms.n32()) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], d}, [Nt.Number.u32{U32{x}}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.u32{}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => one(xs, Nt.Num.u32{}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, a0, [z]), n1 => f(n1))))

def u32.nat(+d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: U32 -> @+y: Nat -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], d}, [Nt.Number.u32{x}, Nt.Number.nat{y}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => two(xs, Nt.Num.u32{}, Nt.Num.nat{}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, a0, [z, y]), n1 => Vn.nat.use(y, gy, z => Ok(ds, k, kf, a0, [Nt.Number.u32{U32{n1}}, z]), n2 => f(U32{n1}, n2)))))

def w_two(+n: Nat, +d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.word{n}, Nt.Num.word{n}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: Word(n) -> @+y: Word(n) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{n}, Nt.Num.word{n}], d}, [Nt.Number.word{n, x}, Nt.Number.word{n, y}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.word{n}, Nt.Num.word{n}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => two(xs, Nt.Num.word{n}, Nt.Num.word{n}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => y => gx => gy => Vn.word.use(n, x, gx, z => Ok(ds, k, kf, a0, [z, y]), n1 => Vn.word.use(n, y, gy, z => Ok(ds, k, kf, a0, [Nt.Number.word{n, n1}, z]), n2 => f(n1, n2)))))

def w_one(+n: Nat, +d: Fc.Does, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  ha: {Some{Fc.Arith{[Nt.Num.word{n}], d}} == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  f: @+x: Word(n) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{n}], d}, [Nt.Number.word{n, x}])) -> Ok(ds, k, kf, a, xs):
  +a0 = {Fc.Arith{[Nt.Num.word{n}], d} : Fc.Arith}
  use.arith(a0, a, ds, k, kf, xs, ha, hx, h0 => one(xs, Nt.Num.word{n}, h0, ys => Ok(ds, k, kf, a0, ys),
    x => gx => Vn.word.use(n, x, gx, z => Ok(ds, k, kf, a0, [z]), n1 => f(n1))))

def a.word_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_cmp{}), xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith.word{Fc.Does.cmp{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs):
  match xs:
    case Con{Nt.Number.nat{+m}, +ys}:
      two(ys, Nt.Num.word{m}, Nt.Num.word{m}, hx, zs => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.nat{m}, zs}),
        x => y => gx => gy => Vn.word.use(m, x, gx, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, z, y]),
          a => Vn.word.use(m, y, gy, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, Nt.Number.word{m, a}, z]),
            b => (Nu.Cmp.val(Word.cmp(m, a, b)), Nu.r.word_cmp(m, a, b), Pr.k.word_cmp()(ds, k, kf, h, m, a, b)))))
    case Nil{}: K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Nil{}), hx)
    case Con{Nt.Number.u32{+m}, +ys}: K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.u32{m}, ys}), hx)
    case Con{Nt.Number.word{+m, +w}, +ys}: K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.word{m, w}, ys}), hx)

def a.word_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_to_nat{}), xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith.nat{}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith.nat{}, xs):
  match xs:
    case Con{Nt.Number.nat{+m}, +ys}:
      one(ys, Nt.Num.word{m}, hx, zs => Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.nat{m}, zs}),
        x => gx => Vn.word.use(m, x, gx, z => Ok(ds, k, kf, Fc.Arith.nat{}, [Nt.Number.nat{m}, z]),
          a => (D.K.nat(Word.to_nat(m, a)), Nu.r.word_to_nat(m, a), Pr.k.word_to_nat()(ds, k, kf, h, m, a))))
    case Nil{}: K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Nil{}), hx)
    case Con{Nt.Number.u32{+m}, +ys}: K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.u32{m}, ys}), hx)
    case Con{Nt.Number.word{+m, +w}, +ys}: K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.word{m, w}, ys}), hx)

# What Build says
# ---------------

def a.flo.of(two: Bool, +o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, Cf.P(o)), +g: {F32.Flo.is_two(o) == two : Bool}, ha: {Fc.Arith.flo.of(two, o) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match two:
    case True{}:
      w_two(Nms.n32(), Fc.Does.prim{Nt.Prim.f32{o}}, ds, k, kf, a, xs, ha, hx, x => y =>
        (D.K.word(Nms.n32(), F32.Flo.run(o, x, y)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m => Nu.Num.val(m), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), x}, Nt.Number.word{Nms.n32(), y}), Some{Nt.Number.word{Nms.n32(), F32.Flo.run(o, x, y)}}, Cf.run(True{}, o, x, y, g)), Cf.two(o, ds, k, kf, h, x, y, g)))
    case False{}:
      w_one(Nms.n32(), Fc.Does.prim{Nt.Prim.f32{o}}, ds, k, kf, a, xs, ha, hx, x =>
        (D.K.word(Nms.n32(), F32.Flo.run(o, x, x)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m => Nu.Num.val(m), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{Nms.n32(), x}, Nt.Number.word{Nms.n32(), x}), Some{Nt.Number.word{Nms.n32(), F32.Flo.run(o, x, x)}}, Cf.run(False{}, o, x, x, g)), Cf.one(o, ds, k, kf, h, x, g)))

def a.flo(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{f}), hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}, ha: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match m:
    case Some{+o}:
      a.flo.of(F32.Flo.is_two(o), o, ds, k, kf, a, xs, (%Cf.def.is(f, o, hm) : Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{_}); h : Ps.Is(Bd.Defs.of(ds), k, Cf.P(o))), {==}, ha, hx)
    case None{}:
      Sk.none.some(Fc.Arith, Ok(ds, k, kf, a, xs), a, ha)

def arith.dead(m: Maybe<&2, Fc.Arith>) -> Bool:
  match m:
    case None{}: True{}
    case Some{Fc.Arith.form{_}}: True{}
    case _: False{}

def dead.no(m: Maybe<&2, Fc.Arith>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, -G: Type, hd: {arith.dead(m) == True{} : Bool}, ha: {m == Some{a} : Maybe<&2, Fc.Arith>}, hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> G:
  match m:
    case None{}:
      Sk.none.some(Fc.Arith, G, a, ha)
    case Some{Fc.Arith.form{+p}}:
      K.ff(G, (%Equal.sym(Fc.Arith, Fc.Arith.form{p}, a, Sk.some.inj(Fc.Arith, Fc.Arith.form{p}, a, ha)) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx))
    case Some{Fc.Arith{_, _}}:
      K.ff(G, hd)
    case Some{Fc.Arith.word{_}}:
      K.ff(G, hd)
    case Some{Fc.Arith.nat{}}:
      K.ff(G, hd)

def all.arith(q: Vp.ArithPrim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, Vp.arith.prim(q)), ha: {Fc.Arith.of(Vp.arith.prim(q)) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match q:
    case Vp.AP.nat_add{}: nat2(Fc.Does.prim{Nt.Prim.nat_add{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.nat(Nat.add(x, y)), {==}, Pr.k.nat_add()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_sub{}: nat2(Fc.Does.prim{Nt.Prim.nat_sub{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.nat(Nat.sub(x, y)), {==}, Pr.k.nat_sub()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_mul{}: nat2(Fc.Does.prim{Nt.Prim.nat_mul{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.nat(Nat.mul(x, y)), {==}, Pr.k.nat_mul()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_double{}: nat1(Fc.Does.prim{Nt.Prim.nat_double{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.nat(Nat.double(x)), {==}, Pr.k.nat_double()(ds, k, kf, h, x)))
    case Vp.AP.nat_cmp{}: nat2(Fc.Does.cmp{}, ds, k, kf, a, xs, ha, hx, x => y => (Nu.Cmp.val(Nat.cmp(x, y)), Nu.r.nat_cmp(x, y), Pr.k.nat_cmp()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_eq{}: nat2(Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_eq(x, y)), Nu.r.nat_is_eq(x, y), Pr.k.nat_is_eq()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_ne{}: nat2(Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_ne(x, y)), Nu.r.nat_is_ne(x, y), Pr.k.nat_is_ne()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_lt{}: nat2(Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_lt(x, y)), Nu.r.nat_is_lt(x, y), Pr.k.nat_is_lt()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_le{}: nat2(Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_le(x, y)), Nu.r.nat_is_le(x, y), Pr.k.nat_is_le()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_gt{}: nat2(Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_gt(x, y)), Nu.r.nat_is_gt(x, y), Pr.k.nat_is_gt()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_is_ge{}: nat2(Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Nat.is_ge(x, y)), Nu.r.nat_is_ge(x, y), Pr.k.nat_is_ge()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_min{}: nat2(Fc.Does.min{}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.nat(Nat.min(x, y)), Nu.r.nat_min(x, y), Pr.k.nat_min()(ds, k, kf, h, x, y)))
    case Vp.AP.nat_max{}: nat2(Fc.Does.max{}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.nat(Nat.max(x, y)), Nu.r.nat_max(x, y), Pr.k.nat_max()(ds, k, kf, h, x, y)))
    case Vp.AP.word_cmp{}: use.arith(Fc.Arith.word{Fc.Does.cmp{}}, a, ds, k, kf, xs, ha, hx, h0 => a.word_cmp(ds, k, kf, h, xs, h0))
    case Vp.AP.word_to_nat{}: use.arith(Fc.Arith.nat{}, a, ds, k, kf, xs, ha, hx, h0 => a.word_to_nat(ds, k, kf, h, xs, h0))
    case Vp.AP.u32_add{}: u32_two(Fc.Does.prim{Nt.Prim.u32_add{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.add(x, y)), {==}, Pr.k.u32_add()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_sub{}: u32_two(Fc.Does.prim{Nt.Prim.u32_sub{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.sub(x, y)), {==}, Pr.k.u32_sub()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_mul{}: u32_two(Fc.Does.prim{Nt.Prim.u32_mul{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.mul(x, y)), {==}, Pr.k.u32_mul()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_div{}: u32_two(Fc.Does.prim{Nt.Prim.u32_div{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.div(x, y)), {==}, Pr.k.u32_div()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_mod{}: u32_two(Fc.Does.prim{Nt.Prim.u32_mod{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.mod(x, y)), {==}, Pr.k.u32_mod()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_and{}: u32_two(Fc.Does.prim{Nt.Prim.u32_and{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.and(x, y)), {==}, Pr.k.u32_and()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_or{}: u32_two(Fc.Does.prim{Nt.Prim.u32_or{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.or(x, y)), {==}, Pr.k.u32_or()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_xor{}: u32_two(Fc.Does.prim{Nt.Prim.u32_xor{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.xor(x, y)), {==}, Pr.k.u32_xor()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_not{}: u32_one(Fc.Does.prim{Nt.Prim.u32_not{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(U32.not(U32{x})), {==}, Pr.k.u32_not()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_inc{}: u32_one(Fc.Does.prim{Nt.Prim.u32_inc{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(U32.inc(U32{x})), {==}, Pr.k.u32_inc()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_shl{}: u32_one(Fc.Does.prim{Nt.Prim.u32_shl{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(U32.shl(U32{x})), {==}, Pr.k.u32_shl()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_shr{}: u32_one(Fc.Does.prim{Nt.Prim.u32_shr{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(U32.shr(U32{x})), {==}, Pr.k.u32_shr()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_shln{}: u32.nat(Fc.Does.prim{Nt.Prim.u32_shln{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.shln(x, y)), {==}, Pr.k.u32_shln()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_shrn{}: u32.nat(Fc.Does.prim{Nt.Prim.u32_shrn{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.shrn(x, y)), {==}, Pr.k.u32_shrn()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_cmp{}: u32_two(Fc.Does.cmp{}, ds, k, kf, a, xs, ha, hx, x => y => (Nu.Cmp.val(U32.cmp(x, y)), Nu.r.u32_cmp(x, y), Pr.k.u32_cmp()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_eq{}: u32_two(Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_eq(x, y)), Nu.r.u32_is_eq(x, y), Pr.k.u32_is_eq()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_ne{}: u32_two(Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_ne(x, y)), Nu.r.u32_is_ne(x, y), Pr.k.u32_is_ne()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_lt{}: u32_two(Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_lt(x, y)), Nu.r.u32_is_lt(x, y), Pr.k.u32_is_lt()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_le{}: u32_two(Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_le(x, y)), Nu.r.u32_is_le(x, y), Pr.k.u32_is_le()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_gt{}: u32_two(Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_gt(x, y)), Nu.r.u32_is_gt(x, y), Pr.k.u32_is_gt()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_ge{}: u32_two(Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(U32.is_ge(x, y)), Nu.r.u32_is_ge(x, y), Pr.k.u32_is_ge()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_is_zero{}: u32_one(Fc.Does.zero{}, ds, k, kf, a, xs, ha, hx, x => (D.K.bool(U32.is_zero(U32{x})), Nu.r.u32_is_zero(U32{x}), Pr.k.u32_is_zero()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_min{}: u32_two(Fc.Does.min{}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.min(x, y)), Nu.r.u32_min(x, y), Pr.k.u32_min()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_max{}: u32_two(Fc.Does.max{}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.u32(U32.max(x, y)), Nu.r.u32_max(x, y), Pr.k.u32_max()(ds, k, kf, h, x, y)))
    case Vp.AP.u32_to_nat{}: u32_one(Fc.Does.prim{Nt.Prim.u32_to_nat{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.nat(U32.to_nat(U32{x})), {==}, Pr.k.u32_to_nat()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_popcount{}: u32_one(Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, ds, k, kf, a, xs, ha, hx, x => (D.K.nat(U32.popcount(U32{x})), {==}, Pr.k.u32_popcount()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_ctz{}: u32_one(Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, ds, k, kf, a, xs, ha, hx, x => (D.K.nat(U32.ctz(U32{x})), {==}, Pr.k.u32_ctz()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_log2{}: u32_one(Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, ds, k, kf, a, xs, ha, hx, x => (D.K.nat(U32.log2(U32{x})), {==}, Pr.k.u32_log2()(ds, k, kf, h, U32{x})))
    case Vp.AP.u32_from_nat{}: nat1(Fc.Does.prim{Nt.Prim.u32_from_nat{}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(U32.from_nat(x)), {==}, Pr.k.u32_from_nat()(ds, k, kf, h, x)))
    case Vp.AP.byte_is_eq{}: w_two(8n, Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}, ds, k, kf, a, xs, ha, hx, x => y => (D.K.bool(Sd.Byte.is_eq(x, y)), Nu.r.byte_is_eq(x, y), Pr.k.byte_is_eq()(ds, k, kf, h, x, y)))
    case Vp.AP.byte_from_u32{}: u32_one(Fc.Does.prim{Nt.Prim.u32_fit{8n}}, ds, k, kf, a, xs, ha, hx, x => (D.K.word(8n, Sd.Byte.from_u32(U32{x})), Equal.cong(Word(8n), Maybe<&2, Cd.Val>, w => Some{D.K.word(8n, w)}, Sd.Word.resize(Nms.n32(), 8n, x), Sd.Word.low(8n, Nms.n24(), x), W.resize.low(8n, Nms.n24(), x)), Pr.k.byte_from_u32()(ds, k, kf, h, U32{x})))
    case Vp.AP.byte_to_u32{}: w_one(8n, Fc.Does.prim{Nt.Prim.word_u32{8n}}, ds, k, kf, a, xs, ha, hx, x => (D.K.u32(Sd.Byte.to_u32(x)), Equal.cong(Word(Nms.n32()), Maybe<&2, Cd.Val>, w => Some{D.K.u32(U32{w})}, Sd.Word.resize(8n, Nms.n32(), x), Sd.Word.pad(8n, Nms.n24(), x), W.resize.pad(8n, Nms.n24(), x)), Pr.k.byte_to_u32()(ds, k, kf, h, x)))
    case Vp.AP.nat_divmod{}: nat2(Fc.Does.divmod{}, ds, k, kf, a, xs, ha, hx, x => y => (Nu.Pair.of(D.K.nat(Nat.div(x, y)), D.K.nat(Nat.mod(x, y))), Nu.r.nat_divmod(x, y), Pr.k.nat_divmod(ds, k, kf, h, x, y)))

def AllRes(b: Bool, T: Type) -> Type:
  match b:
    case True{}: Unit
    case False{}: T

def all.use(b: Bool, +p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>,
  +h: Ps.Is(Bd.Defs.of(ds), k, p), ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool},
  eb: {arith.dead(Fc.Arith.of(p)) == b : Bool}, res: AllRes(b, @+h0: Ps.Is(Bd.Defs.of(ds), k, p) -> {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs))) -> Ok(ds, k, kf, a, xs):
  match b:
    case True{}: dead.no(Fc.Arith.of(p), a, xs, Ok(ds, k, kf, a, xs), eb, ha, hx)
    case False{}: res(h, ha)

def all.res(b: Bool, -T: Type, f: T) -> AllRes(b, T):
  match b:
    case True{}: Unit{}
    case False{}: f

def all(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, p), ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  all.use(arith.dead(Fc.Arith.of(p)), p, ds, k, kf, a, xs, h, ha, hx, {==},
    Vp.prim.at(True{}, False{}, True{}, Bool, p, q => arith.dead(Fc.Arith.of(q)), _ => True{},
      q => r => AllRes(r, @+h0: Ps.Is(Bd.Defs.of(ds), k, q) -> {Fc.Arith.of(q) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs)),
      _ => Unit{}, {==},
      f => all.res(arith.dead(Fc.Arith.of(Pm.Prim.flt{f})), @+h0: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{f}) -> {Fc.Arith.of(Pm.Prim.flt{f}) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs), h0 => ha0 => a.flo(Fc.Flt.flo(f), f, ds, k, kf, a, xs, h0, {==}, ha0, hx)),
      Unit{},
      q => all.res(arith.dead(Fc.Arith.of(Vp.arith.prim(q))), @+h0: Ps.Is(Bd.Defs.of(ds), k, Vp.arith.prim(q)) -> {Fc.Arith.of(Vp.arith.prim(q)) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs), h0 => ha0 => all.arith(q, ds, k, kf, a, xs, h0, ha0, hx))))

# all flags are False{}
def live(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.not(d) && live(rest)

def live.ok(m: Maybe<&2, Fc.Arith>, ds: List<&2, Bool>) -> Bool:
  match m:
    case Some{_}: live(ds)
    case None{}: True{}

def flo.live(o: F32.Flo, -ns: List<&2, List<&2, Word(8n)>>) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Cf.P(o), ns)), G.tm(Cf.P(o), ns))) == True{} : Bool}:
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

def flt.live(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}, ha: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))) == True{} : Bool}:
  match m:
    case Some{+o}:
      %Equal.sym(Pm.Flt, f, Cf.Def(o), Cf.def.is(f, o, hm)) : {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, ns)), G.tm(Pm.Prim.flt{_}, ns))) == True{} : Bool}
      flo.live(o, ns)
    case None{}:
      Sk.none.some(Fc.Arith, {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))) == True{} : Bool}, a, ha)

# the arguments of a primitive are live
def all.live(+p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, +ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns))) == True{} : Bool}:
  +e = Vp.prim.at(True{}, False{}, False{}, Bool, p,
    q => live.ok(Fc.Arith.of(q), Fc.Def.args(Nv.Term.is_fun(G.tm(q, ns)), G.tm(q, ns))),
    _ => True{},
    q => r => @+ha0: {Fc.Arith.of(q) == Some{a} : Maybe<&2, Fc.Arith>} -> {r == True{} : Bool},
    _ => _ => {==}, {==},
    f => ha0 => (%Equal.sym(Maybe<&2, Fc.Arith>, Fc.Arith.of(Pm.Prim.flt{f}), Some{a}, ha0) : {live.ok(_, Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))) == True{} : Bool}; flt.live(Fc.Flt.flo(f), f, ns, a, {==}, ha0)),
    Unit{}, Unit{})(ha)
  (%ha : {live.ok(_, Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns))) == True{} : Bool}; e)

def Info.arith(i: Fc.Info) -> Maybe<&2, Fc.Arith>:
  match i:
    case Fc.Info{_, _, _, a, _}:
      a

# the def k is a primitive that is the arithmetic a
def Prim.is(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -a: Fc.Arith) -> Data:
  Sigma<&2, &2, Pm.Prim, p => K.P2(Ps.Is(Bd.Defs.of(ds), k, p), {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>})>

def prim.of(m: Maybe<&2, Pm.Prim>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -a: Fc.Arith, e: {Pm.Prims.at(Bd.Defs.of(ds), k) == m : Maybe<&2, Pm.Prim>}, h: {Maybe.bind(&2, Pm.Prim, Fc.Arith, m, q => Fc.Arith.of(q)) == Some{a} : Maybe<&2, Fc.Arith>}) -> Prim.is(ds, k, a):
  match m:
    case Some{+p}:
      (p, e, h)
    case None{}:
      Sk.none.some(Fc.Arith, Prim.is(ds, k, a), a, h)

def ok.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}, h: Prim.is(ds, k, a)) -> Ok(ds, k, kf, a, xs):
  (+p, +hp, ha) = h
  all(p, ds, k, kf, a, xs, hp, ha, hx)

def live.has(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +p: Pm.Prim, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, g: @+ns: List<&2, List<&2, Word(8n)>> -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns))) == True{} : Bool}, h: Pr.Has(ds, k, p)) ->
  {live(Fc.Def.args(Nv.Term.is_fun(v), v)) == True{} : Bool}:
  (+ok, e) = h
  (+ns, hb) = e
  %Fw.some.inj(Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), v, Equal.trans(Maybe<Bk.Term>, Some{Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))}, Gh.bod(El.Book.get(ds, k)), Some{v}, Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))}, hb), b)) :
    {live(Fc.Def.args(Nv.Term.is_fun(_), _)) == True{} : Bool}
  %Equal.sym(List<&2, Bool>, Fc.Def.args(Nv.Term.is_fun(Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))), Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))), Fc.Def.args(Nv.Term.is_fun(G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})), Pr.args.ren(Pm.Px.ren(Pm.Px.of(k)), ok, G.tm(p, Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns}))) : {live(_) == True{} : Bool}
  g(Con{Pm.Ren.name(Pm.Px.ren(Pm.Px.of(k)), k), ns})

def live.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +a: Fc.Arith, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, h: Prim.is(ds, k, a)) -> {live(Fc.Def.args(Nv.Term.is_fun(v), v)) == True{} : Bool}:
  (+p, +hp, +ha) = h
  live.has(ds, k, v, p, b, ns => all.live(p, ns, a, ha), Pr.has(ds, k, p, hp))

def arith.found(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, f: Df.Found<ds, k>) ->
  K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}):
  match f:
    case Df.Found.none{_, g}:
      Df.info.no(K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}), i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), None{}, Df.info.lookup(~limits, ds, k, None{}, g)), h))
    case Df.Found.def{+v, +b, _, g}:
      +j = Df.info(~limits, ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{j}, Df.info.lookup(~limits, ds, k, Some{Df.core(k, v)}, g)), h)) : {j == i : Fc.Info}}
      +hp = {prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Prim.is(ds, k, a)}
      %ij : K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{_})) == True{} : Bool})
      (hp, live.of(ds, k, v, a, b, hp))

# FACT 1d: Build says that the def k is the arithmetic a. On numbers xs of the kinds that a
# asks for, K's call of k gives the value that the optimizer computes
def arith(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}, +kf: List<&2, Cd.Frame>) -> Ok(ds, k, kf, a, xs):
  ok.of(ds, k, kf, a, xs, hx, K.p2.fst(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(~limits, ds, k, i, h, a, ha, Df.found(ds, k))))

# the primitive that a def with the arithmetic a is
def arith.prim(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> Prim.is(ds, k, a):
  K.p2.fst(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(~limits, ds, k, i, h, a, ha, Df.found(ds, k)))

# FACT 1d: and all its arguments are live
def arith.live(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Info.args(Some{i})) == True{} : Bool}:
  K.p2.snd(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(~limits, ds, k, i, h, a, ha, Df.found(ds, k)))

# Calls: the defs that are arithmetic
# ===================================
#
# Build says of the def k that it is the arithmetic a. Then its arguments are live
# (arith.live), and K's call of k on numbers of the kinds that a asks for gives the value
# that the optimizer computes, to any frames (arith).

import Base
import ../../../Shared/shared.bend as Sd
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

def aget(m: Maybe<&2, Fc.Arith>, d: Fc.Arith) -> Fc.Arith:
  match m:
    case Some{a}:
      a
    case None{}:
      d

def asome(m: Maybe<&2, Fc.Arith>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def arith.no(-X: Type, -a: Fc.Arith, e: {None{} == Some{a} : Maybe<&2, Fc.Arith>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Fc.Arith>, Bool, m => asome(m), None{}, Some{a}, e))

def arith.inj(+a: Fc.Arith, -b: Fc.Arith, e: {Some{a} == Some{b} : Maybe<&2, Fc.Arith>}) -> {a == b : Fc.Arith}:
  Equal.cong(Maybe<&2, Fc.Arith>, Fc.Arith, m => aget(m, a), Some{a}, Some{b}, e)

# One primitive after the other
# -----------------------------

def a.nat_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_add{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.add(a, b)), {==}, Pr.k.nat_add(ds, k, kf, h, a, b)))))

def a.nat_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_sub{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.sub(a, b)), {==}, Pr.k.nat_sub(ds, k, kf, h, a, b)))))

def a.nat_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_mul{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.mul(a, b)), {==}, Pr.k.nat_mul(ds, k, kf, h, a, b)))))

def a.nat_divmod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, [Nt.Number.nat{a}, z]), b => (Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b))), Nu.r.nat_divmod(a, b), Pr.k.nat_divmod(ds, k, kf, h, a, b)))))

def a.nat_double(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_double{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, xs):
  one(xs, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, ys), x => gx => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, [z]), a => (D.K.nat(Nat.double(a)), {==}, Pr.k.nat_double(ds, k, kf, h, a))))

def a.nat_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_cmp{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, [Nt.Number.nat{a}, z]), b => (Nu.Cmp.val(Nat.cmp(a, b)), Nu.r.nat_cmp(a, b), Pr.k.nat_cmp(ds, k, kf, h, a, b)))))

def a.nat_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_eq{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_eq(a, b)), Nu.r.nat_is_eq(a, b), Pr.k.nat_is_eq(ds, k, kf, h, a, b)))))

def a.nat_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ne{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_ne(a, b)), Nu.r.nat_is_ne(a, b), Pr.k.nat_is_ne(ds, k, kf, h, a, b)))))

def a.nat_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_lt{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_lt(a, b)), Nu.r.nat_is_lt(a, b), Pr.k.nat_is_lt(ds, k, kf, h, a, b)))))

def a.nat_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_le{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_le(a, b)), Nu.r.nat_is_le(a, b), Pr.k.nat_is_le(ds, k, kf, h, a, b)))))

def a.nat_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_gt{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_gt(a, b)), Nu.r.nat_is_gt(a, b), Pr.k.nat_is_gt(ds, k, kf, h, a, b)))))

def a.nat_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ge{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_ge(a, b)), Nu.r.nat_is_ge(a, b), Pr.k.nat_is_ge(ds, k, kf, h, a, b)))))

def a.nat_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_min{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.min(a, b)), Nu.r.nat_min(a, b), Pr.k.nat_min(ds, k, kf, h, a, b)))))

def a.nat_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_max{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.max(a, b)), Nu.r.nat_max(a, b), Pr.k.nat_max(ds, k, kf, h, a, b)))))

def a.u32_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_cmp{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, [Nt.Number.u32{U32{a}}, z]), b => (Nu.Cmp.val(U32.cmp(U32{a}, U32{b})), Nu.r.u32_cmp(U32{a}, U32{b}), Pr.k.u32_cmp(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_eq{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_eq(U32{a}, U32{b})), Nu.r.u32_is_eq(U32{a}, U32{b}), Pr.k.u32_is_eq(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ne{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_ne(U32{a}, U32{b})), Nu.r.u32_is_ne(U32{a}, U32{b}), Pr.k.u32_is_ne(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_lt{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_lt(U32{a}, U32{b})), Nu.r.u32_is_lt(U32{a}, U32{b}), Pr.k.u32_is_lt(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_le{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_le(U32{a}, U32{b})), Nu.r.u32_is_le(U32{a}, U32{b}), Pr.k.u32_is_le(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_gt{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_gt(U32{a}, U32{b})), Nu.r.u32_is_gt(U32{a}, U32{b}), Pr.k.u32_is_gt(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ge{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_ge(U32{a}, U32{b})), Nu.r.u32_is_ge(U32{a}, U32{b}), Pr.k.u32_is_ge(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_min{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.min(U32{a}, U32{b})), Nu.r.u32_min(U32{a}, U32{b}), Pr.k.u32_min(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_max{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.max(U32{a}, U32{b})), Nu.r.u32_max(U32{a}, U32{b}), Pr.k.u32_max(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_add{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.add(U32{a}, U32{b})), {==}, Pr.k.u32_add(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_sub{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.sub(U32{a}, U32{b})), {==}, Pr.k.u32_sub(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mul{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.mul(U32{a}, U32{b})), {==}, Pr.k.u32_mul(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_div(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_div{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.div(U32{a}, U32{b})), {==}, Pr.k.u32_div(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_mod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mod{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.mod(U32{a}, U32{b})), {==}, Pr.k.u32_mod(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_and{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.and(U32{a}, U32{b})), {==}, Pr.k.u32_and(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_or{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.or(U32{a}, U32{b})), {==}, Pr.k.u32_or(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_xor(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_xor{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.xor(U32{a}, U32{b})), {==}, Pr.k.u32_xor(ds, k, kf, h, U32{a}, U32{b})))))

def a.u32_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_not{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, [z]), a => (D.K.u32(U32.not(U32{a})), {==}, Pr.k.u32_not(ds, k, kf, h, U32{a}))))

def a.u32_inc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_inc{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, [z]), a => (D.K.u32(U32.inc(U32{a})), {==}, Pr.k.u32_inc(ds, k, kf, h, U32{a}))))

def a.u32_shl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shl{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, [z]), a => (D.K.u32(U32.shl(U32{a})), {==}, Pr.k.u32_shl(ds, k, kf, h, U32{a}))))

def a.u32_shr(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shr{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, [z]), a => (D.K.u32(U32.shr(U32{a})), {==}, Pr.k.u32_shr(ds, k, kf, h, U32{a}))))

def a.u32_shln(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shln{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.shln(U32{a}, b)), {==}, Pr.k.u32_shln(ds, k, kf, h, U32{a}, b)))))

def a.u32_shrn(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shrn{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.shrn(U32{a}, b)), {==}, Pr.k.u32_shrn(ds, k, kf, h, U32{a}, b)))))

def a.u32_is_zero(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_zero{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, [z]), a => (D.K.bool(U32.is_zero(U32{a})), Nu.r.u32_is_zero(U32{a}), Pr.k.u32_is_zero(ds, k, kf, h, U32{a}))))

def a.u32_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_to_nat{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, [z]), a => (D.K.nat(U32.to_nat(U32{a})), {==}, Pr.k.u32_to_nat(ds, k, kf, h, U32{a}))))

def a.u32_popcount(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_popcount{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, [z]), a => (D.K.nat(U32.popcount(U32{a})), {==}, Pr.k.u32_popcount(ds, k, kf, h, U32{a}))))

def a.u32_ctz(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_ctz{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, [z]), a => (D.K.nat(U32.ctz(U32{a})), {==}, Pr.k.u32_ctz(ds, k, kf, h, U32{a}))))

def a.u32_log2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_log2{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, [z]), a => (D.K.nat(U32.log2(U32{a})), {==}, Pr.k.u32_log2(ds, k, kf, h, U32{a}))))

def a.u32_from_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_from_nat{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, xs):
  one(xs, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, ys), x => gx => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, [z]), a => (D.K.u32(U32.from_nat(a)), {==}, Pr.k.u32_from_nat(ds, k, kf, h, a))))

def a.byte_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_is_eq{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.word{8n}, Nt.Num.word{8n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.word.use(8n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.word.use(8n, y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.word{8n, a}, z]), b => (D.K.bool(Sd.Byte.is_eq(a, b)), Nu.r.byte_is_eq(a, b), Pr.k.byte_is_eq(ds, k, kf, h, a, b)))))

def a.byte_from_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_from_u32{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, xs):
  one(xs, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, ys), x => gx => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, [z]), a => (D.K.word(8n, Sd.Byte.from_u32(U32{a})), Equal.cong(Word(8n), Maybe<&2, Cd.Val>, w => Some{D.K.word(8n, w)}, Sd.Word.resize(32n, 8n, a), Sd.Word.low(8n, 24n, a), W.resize.low(8n, 24n, a)), Pr.k.byte_from_u32(ds, k, kf, h, U32{a}))))

def a.byte_to_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_to_u32{}), +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, xs):
  one(xs, Nt.Num.word{8n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, ys), x => gx => Vn.word.use(8n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, [z]), a => (D.K.u32(Sd.Byte.to_u32(a)), Equal.cong(Word(32n), Maybe<&2, Cd.Val>, w => Some{D.K.u32(U32{w})}, Sd.Word.resize(8n, 32n, a), Sd.Word.pad(8n, 24n, a), W.resize.pad(8n, 24n, a)), Pr.k.byte_to_u32(ds, k, kf, h, a))))

def a.word_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_cmp{}), xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith.word{Fc.Does.cmp{}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs):
  match xs:
    case Nil{}:
      K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Nil{}), hx)
    case Con{Nt.Number.nat{+m}, +ys}:
      two(ys, Nt.Num.word{m}, Nt.Num.word{m}, hx, zs => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.nat{m}, zs}), x => y => gx => gy => Vn.word.use(m, x, gx, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, z, y]), a => Vn.word.use(m, y, gy, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, Nt.Number.word{m, a}, z]), b => (Nu.Cmp.val(Word.cmp(m, a, b)), Nu.r.word_cmp(m, a, b), Pr.k.word_cmp(ds, k, kf, h, m, a, b)))))
    case Con{Nt.Number.u32{+m}, +ys}:
      K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.u32{m}, ys}), hx)
    case Con{Nt.Number.word{+m, +w}, +ys}:
      K.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.word{m, w}, ys}), hx)

def a.word_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_to_nat{}), xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(Fc.Arith.nat{}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith.nat{}, xs):
  match xs:
    case Nil{}:
      K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Nil{}), hx)
    case Con{Nt.Number.nat{+m}, +ys}:
      one(ys, Nt.Num.word{m}, hx, zs => Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.nat{m}, zs}), x => gx => Vn.word.use(m, x, gx, z => Ok(ds, k, kf, Fc.Arith.nat{}, [Nt.Number.nat{m}, z]), a => (D.K.nat(Word.to_nat(m, a)), Nu.r.word_to_nat(m, a), Pr.k.word_to_nat(ds, k, kf, h, m, a))))
    case Con{Nt.Number.u32{+m}, +ys}:
      K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.u32{m}, ys}), hx)
    case Con{Nt.Number.word{+m, +w}, +ys}:
      K.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.word{m, w}, ys}), hx)

# What Build says
# ---------------

# of a form it says nothing: Arith.fits is False{}
def form.no(+p: Pm.Prim, -G: Type, -a: Fc.Arith, +xs: List<&2, Nt.Number>, ha: {Some{Fc.Arith.form{p}} == Some{a} : Maybe<&2, Fc.Arith>}, hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> G:
  K.ff(G, (%Equal.sym(Fc.Arith, Fc.Arith.form{p}, a, arith.inj(Fc.Arith.form{p}, a, ha)) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx))

def a.flo.two(+o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Cf.P(o)), +xs: List<&2, Nt.Number>, +g: {F32.Flo.is_two(o) == True{} : Bool}, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs):
  two(xs, Nt.Num.word{32n}, Nt.Num.word{32n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, ys), x => y => gx => gy => Vn.word.use(32n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [z, y]), a => Vn.word.use(32n, y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [Nt.Number.word{32n, a}, z]), b =>
    (D.K.word(32n, F32.Flo.run(o, a, b)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m => Nu.Num.val(m), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}), Some{Nt.Number.word{32n, F32.Flo.run(o, a, b)}}, Cf.run(True{}, o, a, b, g)), Cf.two(o, ds, k, kf, h, a, b, g)))))

def a.flo.one(+o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Cf.P(o)), +xs: List<&2, Nt.Number>, +g: {F32.Flo.is_two(o) == False{} : Bool}, +hx: {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs) == True{} : Bool}) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs):
  one(xs, Nt.Num.word{32n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, ys), x => gx => Vn.word.use(32n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [z]), a =>
    (D.K.word(32n, F32.Flo.run(o, a, a)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m => Nu.Num.val(m), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, a}), Some{Nt.Number.word{32n, F32.Flo.run(o, a, a)}}, Cf.run(False{}, o, a, a, g)), Cf.one(o, ds, k, kf, h, a, g))))

def a.flo.of(two: Bool, +o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, Cf.P(o)), g: {F32.Flo.is_two(o) == two : Bool}, ha: {Fc.Arith.flo.of(two, o) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match two:
    case True{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, ha) : {Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.flo.two(o, ds, k, kf, h, xs, g, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs) == True{} : Bool}))
    case False{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, ha) : {Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.flo.one(o, ds, k, kf, h, xs, g, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs) == True{} : Bool}))

def a.flo(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{f}), hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}, ha: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match m:
    case Some{+o}:
      a.flo.of(F32.Flo.is_two(o), o, ds, k, kf, a, xs, (%Cf.def.is(f, o, hm) : Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{_}); h : Ps.Is(Bd.Defs.of(ds), k, Cf.P(o))), {==}, ha, hx)
    case None{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)

def all(p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, p), ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}) -> Ok(ds, k, kf, a, xs):
  match p:
    case Pm.Prim.flt{+f}:
      a.flo(Fc.Flt.flo(f), f, ds, k, kf, a, xs, h, {==}, ha, hx)
    case Pm.Prim.nat_add{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_add(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_sub{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_sub(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_mul{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_mul(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_double{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_double(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_cmp{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_ne{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_ne(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_lt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_lt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_le{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_le(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_gt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_gt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_is_ge{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_ge(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_min{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_min(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_max{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_max(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs) == True{} : Bool}))
    case Pm.Prim.word_cmp{}:
      +e = {arith.inj(Fc.Arith.word{Fc.Does.cmp{}}, a, ha) : {Fc.Arith.word{Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.word_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith.word{Fc.Does.cmp{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith.word{Fc.Does.cmp{}}, xs) == True{} : Bool}))
    case Pm.Prim.word_to_nat{}:
      +e = {arith.inj(Fc.Arith.nat{}, a, ha) : {Fc.Arith.nat{} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.word_to_nat(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith.nat{}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith.nat{}, xs) == True{} : Bool}))
    case Pm.Prim.u32_add{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_add(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_sub{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_sub(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_mul{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_mul(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_and{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_and(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_or{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_or(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_xor{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_xor(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_not{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_not(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_inc{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_inc(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_shl{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shl(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_shr{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shr(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_shln{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shln(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_shrn{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shrn(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_cmp{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_ne{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_ne(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_lt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_lt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_le{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_le(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_gt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_gt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_ge{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_ge(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_is_zero{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_zero(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_min{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_min(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_max{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_max(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_to_nat{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_to_nat(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_popcount{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_popcount(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_ctz{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_ctz(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_log2{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_log2(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_from_nat{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_from_nat(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, xs) == True{} : Bool}))
    case Pm.Prim.byte_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.byte_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs) == True{} : Bool}))
    case Pm.Prim.byte_from_u32{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.byte_from_u32(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, xs) == True{} : Bool}))
    case Pm.Prim.byte_to_u32{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, a, ha) : {Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.byte_to_u32(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, xs) == True{} : Bool}))
    case Pm.Prim.bool_not{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_and{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_or{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_xor{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_cmp{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_full_add{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_pick{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.cmp_is_eq{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.cmp_is_lt{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.cmp_is_le{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.cmp_is_gt{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.cmp_is_ge{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_zero{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_not{}:
      form.no(Pm.Prim.word_not{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_and{}:
      form.no(Pm.Prim.word_and{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_or{}:
      form.no(Pm.Prim.word_or{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_xor{}:
      form.no(Pm.Prim.word_xor{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_shl_put{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shl{}:
      form.no(Pm.Prim.word_shl{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_shr_pad{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shr{}:
      form.no(Pm.Prim.word_shr{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_cmp_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_inc{}:
      form.no(Pm.Prim.word_inc{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_adc{}:
      form.no(Pm.Prim.word_adc{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_add{}:
      form.no(Pm.Prim.word_add{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_sub{}:
      form.no(Pm.Prim.word_sub{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_mul_go{}:
      form.no(Pm.Prim.word_mul_go{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_mul{}:
      form.no(Pm.Prim.word_mul{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_low{}:
      form.no(Pm.Prim.word_low{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_pad{}:
      form.no(Pm.Prim.word_pad{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.u32_lit0{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_lit1{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_lit_5{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_lit_3{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_lit_f{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_lit_01{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.bool_to_u32{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_log2_go{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shl_out_con{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shl_out{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_divmod_go_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_divmod_go_shl{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_divmod_go_rec{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_divmod_go{}:
      form.no(Pm.Prim.u32_divmod_go{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.u32_div_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_div_if{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_div{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_div(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs) == True{} : Bool}))
    case Pm.Prim.u32_mod_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_mod_if{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_mod{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_mod(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs) == True{} : Bool}))
    case Pm.Prim.nat_divmod_go{}:
      form.no(Pm.Prim.nat_divmod_go{}, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.nat_divmod{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_divmod(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, a, e) : {Nu.Arith.fits(_, xs) == True{} : Bool}; hx : {Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs) == True{} : Bool}))

# all flags are False{}
def live(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.not(d) && live(rest)

def flo.live(o: F32.Flo, -ns: List<&2, List<&2, Word(8n)>>) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Cf.P(o), ns)), G.tm(Cf.P(o), ns))) == True{} : Bool}:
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

def flt.live(m: Maybe<&2, F32.Flo>, +f: Pm.Flt, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, hm: {Fc.Flt.flo(f) == m : Maybe<&2, F32.Flo>}, ha: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))) == True{} : Bool}:
  match m:
    case Some{+o}:
      %Equal.sym(Pm.Flt, f, Cf.Def(o), Cf.def.is(f, o, hm)) : {live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, ns)), G.tm(Pm.Prim.flt{_}, ns))) == True{} : Bool}
      flo.live(o, ns)
    case None{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))) == True{} : Bool}, a, ha)

# the arguments of a primitive are live
def all.live(p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns))) == True{} : Bool}:
  match p:
    case Pm.Prim.flt{+f}:
      flt.live(Fc.Flt.flo(f), f, ns, a, {==}, ha)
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
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_not{}, ns)), G.tm(Pm.Prim.bool_not{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_and{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_and{}, ns)), G.tm(Pm.Prim.bool_and{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_or{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_or{}, ns)), G.tm(Pm.Prim.bool_or{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_xor{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_xor{}, ns)), G.tm(Pm.Prim.bool_xor{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_cmp{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_cmp{}, ns)), G.tm(Pm.Prim.bool_cmp{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_full_add{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_full_add{}, ns)), G.tm(Pm.Prim.bool_full_add{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_pick{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_pick{}, ns)), G.tm(Pm.Prim.bool_pick{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.cmp_is_eq{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.cmp_is_eq{}, ns)), G.tm(Pm.Prim.cmp_is_eq{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.cmp_is_lt{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.cmp_is_lt{}, ns)), G.tm(Pm.Prim.cmp_is_lt{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.cmp_is_le{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.cmp_is_le{}, ns)), G.tm(Pm.Prim.cmp_is_le{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.cmp_is_gt{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.cmp_is_gt{}, ns)), G.tm(Pm.Prim.cmp_is_gt{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.cmp_is_ge{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.cmp_is_ge{}, ns)), G.tm(Pm.Prim.cmp_is_ge{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_zero{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_zero{}, ns)), G.tm(Pm.Prim.word_zero{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_not{}:
      {==}
    case Pm.Prim.word_and{}:
      {==}
    case Pm.Prim.word_or{}:
      {==}
    case Pm.Prim.word_xor{}:
      {==}
    case Pm.Prim.word_shl_put{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_shl_put{}, ns)), G.tm(Pm.Prim.word_shl_put{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_shl{}:
      {==}
    case Pm.Prim.word_shr_pad{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_shr_pad{}, ns)), G.tm(Pm.Prim.word_shr_pad{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_shr{}:
      {==}
    case Pm.Prim.word_cmp_fin{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_cmp_fin{}, ns)), G.tm(Pm.Prim.word_cmp_fin{}, ns))) == True{} : Bool}, a, ha)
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
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit0{}, ns)), G.tm(Pm.Prim.u32_lit0{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_lit1{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit1{}, ns)), G.tm(Pm.Prim.u32_lit1{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_lit_5{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit_5{}, ns)), G.tm(Pm.Prim.u32_lit_5{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_lit_3{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit_3{}, ns)), G.tm(Pm.Prim.u32_lit_3{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_lit_f{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit_f{}, ns)), G.tm(Pm.Prim.u32_lit_f{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_lit_01{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_lit_01{}, ns)), G.tm(Pm.Prim.u32_lit_01{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.bool_to_u32{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.bool_to_u32{}, ns)), G.tm(Pm.Prim.bool_to_u32{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_log2_go{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_log2_go{}, ns)), G.tm(Pm.Prim.u32_log2_go{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_shl_out_con{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_shl_out_con{}, ns)), G.tm(Pm.Prim.word_shl_out_con{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.word_shl_out{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.word_shl_out{}, ns)), G.tm(Pm.Prim.word_shl_out{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_divmod_go_fin{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_divmod_go_fin{}, ns)), G.tm(Pm.Prim.u32_divmod_go_fin{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_divmod_go_shl{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_divmod_go_shl{}, ns)), G.tm(Pm.Prim.u32_divmod_go_shl{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_divmod_go_rec{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_divmod_go_rec{}, ns)), G.tm(Pm.Prim.u32_divmod_go_rec{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_divmod_go{}:
      {==}
    case Pm.Prim.u32_div_fin{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_div_fin{}, ns)), G.tm(Pm.Prim.u32_div_fin{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_div_if{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_div_if{}, ns)), G.tm(Pm.Prim.u32_div_if{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_div{}:
      {==}
    case Pm.Prim.u32_mod_fin{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_mod_fin{}, ns)), G.tm(Pm.Prim.u32_mod_fin{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_mod_if{}:
      arith.no({live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.u32_mod_if{}, ns)), G.tm(Pm.Prim.u32_mod_if{}, ns))) == True{} : Bool}, a, ha)
    case Pm.Prim.u32_mod{}:
      {==}
    case Pm.Prim.nat_divmod_go{}:
      {==}
    case Pm.Prim.nat_divmod{}:
      {==}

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
      arith.no(Prim.is(ds, k, a), a, h)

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

def arith.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, f: Df.Found<ds, k>) ->
  K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}):
  match f:
    case Df.Found.none{_, g}:
      Df.info.no(K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}), i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g), h))
    case Df.Found.def{+v, +b, _, g}:
      +j = Df.info(ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, g), h)) : {j == i : Fc.Info}}
      +hp = {prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Prim.is(ds, k, a)}
      %ij : K.P2(Prim.is(ds, k, a), {live(Fc.Info.args(Some{_})) == True{} : Bool})
      (hp, live.of(ds, k, v, a, b, hp))

# FACT 1d: Build says that the def k is the arithmetic a. On numbers xs of the kinds that a
# asks for, K's call of k gives the value that the optimizer computes
def arith(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, +xs: List<&2, Nt.Number>, +hx: {Nu.Arith.fits(a, xs) == True{} : Bool}, +kf: List<&2, Cd.Frame>) -> Ok(ds, k, kf, a, xs):
  ok.of(ds, k, kf, a, xs, hx, K.p2.fst(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(ds, k, i, h, a, ha, Df.found(ds, k))))

# the primitive that a def with the arithmetic a is
def arith.prim(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> Prim.is(ds, k, a):
  K.p2.fst(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(ds, k, i, h, a, ha, Df.found(ds, k)))

# FACT 1d: and all its arguments are live
def arith.live(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> {live(Fc.Info.args(Some{i})) == True{} : Bool}:
  K.p2.snd(Prim.is(ds, k, a), {live(Fc.Info.args(Some{i})) == True{} : Bool}, arith.found(ds, k, i, h, a, ha, Df.found(ds, k)))

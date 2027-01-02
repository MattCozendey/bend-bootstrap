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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Build/proofs/prims.bend as Pri
import ../../../Shared/proofs/order.bend as Ord
import ./terms.bend as Te

# Numbers of a kind
# -----------------


def one(xs: List<&2, Nt.Number>, +t: Nt.Num, +h: K1.Yes(Nu.Kinds([t], xs)), -G: List<&2, Nt.Number> -> Type, f: @+x: Nt.Number -> Vn.Of(x, t) -> G([x])) -> G(xs):
  match xs:
    case Nil{}:
      K1.ff(G(xs), h)
    case Con{+x, Nil{}}:
      f(x, K1.and.l(Nt.Num.is_eq(Nt.Num.of(x), t), True{}, h))
    case Con{+x, Con{_, _}}:
      K1.ff(G(xs), K1.and.r(Nt.Num.is_eq(Nt.Num.of(x), t), False{}, h))

def two(xs: List<&2, Nt.Number>, +t: Nt.Num, +u: Nt.Num, +h: K1.Yes(Nu.Kinds([t, u], xs)), -G: List<&2, Nt.Number> -> Type, f: @+x: Nt.Number -> @+y: Nt.Number -> Vn.Of(x, t) -> Vn.Of(y, u) -> G([x, y])) -> G(xs):
  match xs:
    case Nil{}:
      K1.ff(G(xs), h)
    case Con{+x, +ys}:
      one(ys, u, K1.and.r(Nt.Num.is_eq(Nt.Num.of(x), t), Nu.Kinds([u], ys), h), zs => G(Con{x, zs}), y => hy => f(x, y, K1.and.l(Nt.Num.is_eq(Nt.Num.of(x), t), Nu.Kinds([u], ys), h), hy))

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
  Sigma<&2, &2, Cd.Val, v => K1.P2({Nu.Arith.val(a, xs) == Some{v} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, kf, lives(xs), v))>

def arith.no(-X: Type, -a: Fc.Arith, e: {None{} == Some{a} : Maybe<&2, Fc.Arith>}) -> X:
  K1.ff(X, Equal.cong(Maybe<&2, Fc.Arith>, Bool, m => By.maybe(Fc.Arith, m, m2 => Bool, False{}, _ => True{}), None{}, Some{a}, e))

def arith.inj(+a: Fc.Arith, -b: Fc.Arith, e: {Some{a} == Some{b} : Maybe<&2, Fc.Arith>}) -> {a == b : Fc.Arith}:
  Equal.cong(Maybe<&2, Fc.Arith>, Fc.Arith, m => By.maybe(Fc.Arith, m, m2 => Fc.Arith, a, a2 => a2), Some{a}, Some{b}, e)
# One primitive after the other
# -----------------------------


def a.word_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_cmp{}), xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith.word{Fc.Does.cmp{}}, xs))) -> Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs):
  match xs:
    case Nil{}:
      K1.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs), hx)
    case Con{Nt.Number.nat{+m}, +ys}:
      two(ys, Nt.Num.word{m}, Nt.Num.word{m}, hx, zs => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, Con{Nt.Number.nat{m}, zs}), x => y => gx => gy => Vn.word.use(m, x, gx, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, z, y]), a => Vn.word.use(m, y, gy, z => Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, [Nt.Number.nat{m}, Nt.Number.word{m, a}, z]), b => (Nu.Cmp.val(Word.cmp(m, a, b)), (+a2 = Word.to_nat(m, a); +b2 = Word.to_nat(m, b); %Equal.sym(Bool, Nat.is_eq(m, m), True{}, Nu.same(m)) : {Nu.Less.val(Nu.Pick.val(Nt.Rel.word(_, Nt.Rel.eq{}, a2, b2), Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt())), Nt.Rel.word(_, Nt.Rel.lt{}, a2, b2)) == Some{Nu.Cmp.val(Word.cmp(m, a, b))} : Maybe<&2, Cd.Val>}; %Nu.word.nat(m, a, b) : {Nu.Less.val(Nu.Pick.val(Some{Cmp.is_eq(Nat.cmp(a2, b2))}, Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt())), Some{Cmp.is_lt(Nat.cmp(a2, b2))}) == Some{Nu.Cmp.val(_)} : Maybe<&2, Cd.Val>}; Nu.pick.cmp(Nat.cmp(a2, b2))), Pr.three(Pm.Prim.word_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(m), Ps.T.word(m, a), Ps.T.word(m, b), Ps.T.cmp(Word.cmp(m, a, b)), D.K.nat(m), D.K.word(m, a), D.K.word(m, b), Nu.Cmp.val(Word.cmp(m, a, b)), Nu.val.nat(m), Nu.val.word(m, a), Nu.val.word(m, b), Nu.val.cmp(Word.cmp(m, a, b)), Nu.dat.nat(m), Nu.dat.word(m, a), Nu.dat.word(m, b), Nu.dat.cmp(Word.cmp(m, a, b)), Ps.word_cmp(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.word_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, m, a, b))))))
    case Con{Nt.Number.u32{_}, _}:
      K1.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs), hx)
    case Con{Nt.Number.word{_, _}, _}:
      K1.ff(Ok(ds, k, kf, Fc.Arith.word{Fc.Does.cmp{}}, xs), hx)

# What Build says
# ---------------

# of a form it says nothing: Arith.fits is False{}
def form.no(+p: Pm.Prim, -G: Type, -a: Fc.Arith, +xs: List<&2, Nt.Number>, ha: {Some{Fc.Arith.form{p}} == Some{a} : Maybe<&2, Fc.Arith>}, hx: K1.Yes(Nu.Arith.fits(a, xs))) -> G:
  K1.ff(G, (%Equal.sym(Fc.Arith, Fc.Arith.form{p}, a, arith.inj(Fc.Arith.form{p}, a, ha)) : K1.Yes(Nu.Arith.fits(_, xs)); hx))

def a.nat_divmod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, [Nt.Number.nat{a}, z]), b => (Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b))), {==}, Pr.two(Pm.Prim.nat_divmod{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.both(Ps.T.nat(Nat.div(a, b)), Ps.T.nat(Nat.mod(a, b))), D.K.nat(a), D.K.nat(b), Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b))), Nu.val.nat(a), Nu.val.nat(b), Nu.val.both(Nat.div(a, b), Nat.mod(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.both(Nat.div(a, b), Nat.mod(a, b)), Ps.nat_divmod(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_divmod{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.u32_mod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mod{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.mod(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_mod{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.mod(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.mod(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.mod(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.mod(U32{a}, U32{b})), Ps.u32_mod(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_mod{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_div(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_div{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.div(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_div{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.div(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.div(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.div(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.div(U32{a}, U32{b})), Ps.u32_div(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_div{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.byte_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_is_eq{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.word{8n}, Nt.Num.word{8n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.word.use(8n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.word.use(8n, y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.word{8n, a}, z]), b => (D.K.bool(Sd.Byte.is_eq(a, b)), (%Nu.word.nat(8n, a, b) : Nu.Pr(Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}, Nt.Number.word{8n, a}, Nt.Number.word{8n, b}, D.K.bool(Cmp.is_eq(_))); Nu.pick.yes(Cmp.is_eq(Nat.cmp(Word.to_nat(8n, a), Word.to_nat(8n, b))))), Pr.two(Pm.Prim.byte_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.byte(a), Ps.T.byte(b), Ps.T.bool(Sd.Byte.is_eq(a, b)), D.K.word(8n, a), D.K.word(8n, b), D.K.bool(Sd.Byte.is_eq(a, b)), Nu.val.word(8n, a), Nu.val.word(8n, b), Nu.val.bool(Sd.Byte.is_eq(a, b)), Nu.dat.word(8n, a), Nu.dat.word(8n, b), Nu.dat.bool(Sd.Byte.is_eq(a, b)), Ps.byte_is_eq(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.byte_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.u32_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_max{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.max(U32{a}, U32{b})), Nu.r.u32_max(U32{a}, U32{b}), Pr.two(Pm.Prim.u32_max{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.max(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.max(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.max(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.max(U32{a}, U32{b})), Ps.u32_max(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_max{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_min{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.min(U32{a}, U32{b})), Nu.r.u32_min(U32{a}, U32{b}), Pr.two(Pm.Prim.u32_min{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.min(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.min(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.min(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.min(U32{a}, U32{b})), Ps.u32_min(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_min{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ge{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_ge(U32{a}, U32{b})), Nu.pick.ge(U32.cmp(U32{a}, U32{b})), Pr.two(Pm.Prim.u32_is_ge{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_ge(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_ge(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_ge(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_ge(U32{a}, U32{b})), Ps.u32_is_ge(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_ge{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_gt{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_gt(U32{a}, U32{b})), (%Equal.sym(Cmp, U32.cmp(U32{b}, U32{a}), Ord.flip(U32.cmp(U32{a}, U32{b})), Ord.u32.flip(U32{a}, U32{b})) : {Nu.Pick.val(Some{Cmp.is_lt(_)}, D.K.bool(True{}), D.K.bool(False{})) == Some{D.K.bool(U32.is_gt(U32{a}, U32{b}))} : Maybe<&2, Cd.Val>}; Nu.pick.gt(U32.cmp(U32{a}, U32{b}))), Pr.two(Pm.Prim.u32_is_gt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_gt(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_gt(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_gt(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_gt(U32{a}, U32{b})), Ps.u32_is_gt(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_gt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_le{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_le(U32{a}, U32{b})), (%Equal.sym(Cmp, U32.cmp(U32{b}, U32{a}), Ord.flip(U32.cmp(U32{a}, U32{b})), Ord.u32.flip(U32{a}, U32{b})) : {Nu.Pick.val(Some{Cmp.is_lt(_)}, D.K.bool(False{}), D.K.bool(True{})) == Some{D.K.bool(U32.is_le(U32{a}, U32{b}))} : Maybe<&2, Cd.Val>}; Nu.pick.le(U32.cmp(U32{a}, U32{b}))), Pr.two(Pm.Prim.u32_is_le{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_le(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_le(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_le(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_le(U32{a}, U32{b})), Ps.u32_is_le(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_le{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_lt{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_lt(U32{a}, U32{b})), Nu.pick.yes(U32.is_lt(U32{a}, U32{b})), Pr.two(Pm.Prim.u32_is_lt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_lt(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_lt(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_lt(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_lt(U32{a}, U32{b})), Ps.u32_is_lt(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_lt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ne{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_ne(U32{a}, U32{b})), Nu.pick.not(U32.is_eq(U32{a}, U32{b})), Pr.two(Pm.Prim.u32_is_ne{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_ne(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_ne(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_ne(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_ne(U32{a}, U32{b})), Ps.u32_is_ne(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_ne{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_eq{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.bool(U32.is_eq(U32{a}, U32{b})), Nu.pick.yes(U32.is_eq(U32{a}, U32{b})), Pr.two(Pm.Prim.u32_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.bool(U32.is_eq(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.bool(U32.is_eq(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.bool(U32.is_eq(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.bool(U32.is_eq(U32{a}, U32{b})), Ps.u32_is_eq(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_cmp{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, [Nt.Number.u32{U32{a}}, z]), b => (Nu.Cmp.val(U32.cmp(U32{a}, U32{b})), Nu.pick.cmp(U32.cmp(U32{a}, U32{b})), Pr.two(Pm.Prim.u32_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.cmp(U32.cmp(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), Nu.Cmp.val(U32.cmp(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.cmp(U32.cmp(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.cmp(U32.cmp(U32{a}, U32{b})), Ps.u32_cmp(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_shrn(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shrn{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.shrn(U32{a}, b)), {==}, Pr.two(Pm.Prim.u32_shrn{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.nat(b), Ps.T.u32(U32.shrn(U32{a}, b)), D.K.u32(U32{a}), D.K.nat(b), D.K.u32(U32.shrn(U32{a}, b)), Nu.val.u32(U32{a}), Nu.val.nat(b), Nu.val.u32(U32.shrn(U32{a}, b)), Nu.dat.u32(U32{a}), Nu.dat.nat(b), Nu.dat.u32(U32.shrn(U32{a}, b)), Ps.u32_shrn(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_shrn{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, b))))))

def a.u32_shln(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shln{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.shln(U32{a}, b)), {==}, Pr.two(Pm.Prim.u32_shln{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.nat(b), Ps.T.u32(U32.shln(U32{a}, b)), D.K.u32(U32{a}), D.K.nat(b), D.K.u32(U32.shln(U32{a}, b)), Nu.val.u32(U32{a}), Nu.val.nat(b), Nu.val.u32(U32.shln(U32{a}, b)), Nu.dat.u32(U32{a}), Nu.dat.nat(b), Nu.dat.u32(U32.shln(U32{a}, b)), Ps.u32_shln(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_shln{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, b))))))

def a.u32_xor(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_xor{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.xor(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_xor{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.xor(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.xor(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.xor(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.xor(U32{a}, U32{b})), Ps.u32_xor(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_xor{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_or{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.or(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_or{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.or(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.or(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.or(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.or(U32{a}, U32{b})), Ps.u32_or(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_or{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_and{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.and(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_and{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.and(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.and(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.and(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.and(U32{a}, U32{b})), Ps.u32_and(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_and{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mul{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.mul(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_mul{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.mul(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.mul(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.mul(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.mul(U32{a}, U32{b})), Ps.u32_mul(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_mul{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_sub{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.sub(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_sub{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.sub(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.sub(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.sub(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.sub(U32{a}, U32{b})), Ps.u32_sub(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_sub{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.u32_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_add{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs):
  two(xs, Nt.Num.u32{}, Nt.Num.u32{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, ys), x => y => gx => gy => Vn.u32.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, [z, y]), a => Vn.u32.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, [Nt.Number.u32{U32{a}}, z]), b => (D.K.u32(U32.add(U32{a}, U32{b})), {==}, Pr.two(Pm.Prim.u32_add{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(U32{a}), Ps.T.u32(U32{b}), Ps.T.u32(U32.add(U32{a}, U32{b})), D.K.u32(U32{a}), D.K.u32(U32{b}), D.K.u32(U32.add(U32{a}, U32{b})), Nu.val.u32(U32{a}), Nu.val.u32(U32{b}), Nu.val.u32(U32.add(U32{a}, U32{b})), Nu.dat.u32(U32{a}), Nu.dat.u32(U32{b}), Nu.dat.u32(U32.add(U32{a}, U32{b})), Ps.u32_add(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.u32_add{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, U32{a}, U32{b}))))))

def a.nat_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_max{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.max(a, b)), (%Equal.sym(Nat, Nat.max(a, b), Bool.pick(Nat, Nat.is_lt(a, b), b, a), Nu.nat.max(a, b)) : Nu.Pr(Fc.Does.max{}, Nu.n(a), Nu.n(b), D.K.nat(_)); Nu.pick.nat(Nat.is_lt(a, b), b, a)), Pr.two(Pm.Prim.nat_max{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.max(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.max(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.max(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.max(a, b)), Ps.nat_max(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_max{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_min{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.min(a, b)), (%Equal.sym(Nat, Nat.min(a, b), Bool.pick(Nat, Nat.is_lt(a, b), a, b), Nu.nat.min(a, b)) : Nu.Pr(Fc.Does.min{}, Nu.n(a), Nu.n(b), D.K.nat(_)); Nu.pick.nat(Nat.is_lt(a, b), a, b)), Pr.two(Pm.Prim.nat_min{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.min(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.min(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.min(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.min(a, b)), Ps.nat_min(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_min{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ge{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_ge(a, b)), Nu.pick.ge(Nat.cmp(a, b)), Pr.two(Pm.Prim.nat_is_ge{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_ge(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_ge(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_ge(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_ge(a, b)), Ps.nat_is_ge(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_ge{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_gt{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_gt(a, b)), (%Equal.sym(Cmp, Nat.cmp(b, a), Ord.flip(Nat.cmp(a, b)), Ord.nat.flip(a, b)) : {Nu.Pick.val(Some{Cmp.is_lt(_)}, D.K.bool(True{}), D.K.bool(False{})) == Some{D.K.bool(Nat.is_gt(a, b))} : Maybe<&2, Cd.Val>}; Nu.pick.gt(Nat.cmp(a, b))), Pr.two(Pm.Prim.nat_is_gt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_gt(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_gt(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_gt(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_gt(a, b)), Ps.nat_is_gt(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_gt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_le{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_le(a, b)), (%Equal.sym(Cmp, Nat.cmp(b, a), Ord.flip(Nat.cmp(a, b)), Ord.nat.flip(a, b)) : {Nu.Pick.val(Some{Cmp.is_lt(_)}, D.K.bool(False{}), D.K.bool(True{})) == Some{D.K.bool(Nat.is_le(a, b))} : Maybe<&2, Cd.Val>}; Nu.pick.le(Nat.cmp(a, b))), Pr.two(Pm.Prim.nat_is_le{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_le(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_le(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_le(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_le(a, b)), Ps.nat_is_le(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_le{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_lt{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_lt(a, b)), Nu.pick.yes(Nat.is_lt(a, b)), Pr.two(Pm.Prim.nat_is_lt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_lt(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_lt(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_lt(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_lt(a, b)), Ps.nat_is_lt(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_lt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ne{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_ne(a, b)), Nu.pick.not(Nat.is_eq(a, b)), Pr.two(Pm.Prim.nat_is_ne{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_ne(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_ne(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_ne(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_ne(a, b)), Ps.nat_is_ne(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_ne{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_eq{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, [Nt.Number.nat{a}, z]), b => (D.K.bool(Nat.is_eq(a, b)), Nu.pick.yes(Nat.is_eq(a, b)), Pr.two(Pm.Prim.nat_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_eq(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_eq(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_eq(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_eq(a, b)), Ps.nat_is_eq(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_cmp{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, [Nt.Number.nat{a}, z]), b => (Nu.Cmp.val(Nat.cmp(a, b)), Nu.pick.cmp(Nat.cmp(a, b)), Pr.two(Pm.Prim.nat_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.cmp(Nat.cmp(a, b)), D.K.nat(a), D.K.nat(b), Nu.Cmp.val(Nat.cmp(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.cmp(Nat.cmp(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.cmp(Nat.cmp(a, b)), Ps.nat_cmp(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_mul{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.mul(a, b)), {==}, Pr.two(Pm.Prim.nat_mul{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.mul(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.mul(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.mul(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.mul(a, b)), Ps.nat_mul(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_mul{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.nat_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_sub{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.sub(a, b)), {==}, Pr.two(Pm.Prim.nat_sub{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.sub(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.sub(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.sub(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.sub(a, b)), Ps.nat_sub(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_sub{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

# One primitive after the other
# -----------------------------

def a.nat_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_add{}), +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs):
  two(xs, Nt.Num.nat{}, Nt.Num.nat{}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, ys), x => y => gx => gy => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, [z, y]), a => Vn.nat.use(y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, [Nt.Number.nat{a}, z]), b => (D.K.nat(Nat.add(a, b)), {==}, Pr.two(Pm.Prim.nat_add{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.add(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.add(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.add(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.add(a, b)), Ps.nat_add(ds, Pri.Defs.whole(ds), Pri.whole.holds(ds), k, Pri.is.whole(ds, k, Pm.Prim.nat_add{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))))))

def a.flo.two(+o: F32.Flo, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Cf.P(o)), +xs: List<&2, Nt.Number>, +g: K1.Yes(F32.Flo.is_two(o)), +hx: K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs))) -> Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs):
  two(xs, Nt.Num.word{32n}, Nt.Num.word{32n}, hx, ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, ys), x => y => gx => gy => Vn.word.use(32n, x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [z, y]), a => Vn.word.use(32n, y, gy, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [Nt.Number.word{32n, a}, z]), b =>
    (D.K.word(32n, F32.Flo.run(o, a, b)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m => Nu.Num.val(m), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a}, Nt.Number.word{32n, b}), Some{Nt.Number.word{32n, F32.Flo.run(o, a, b)}}, Cf.run(True{}, o, a, b, g)), Cf.two(o, ds, k, kf, h, a, b, g)))))

def all(p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +a: Fc.Arith, +xs: List<&2, Nt.Number>, +h: Ps.Is(Bd.Defs.of(ds), k, p), ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}, +hx: K1.Yes(Nu.Arith.fits(a, xs))) -> Ok(ds, k, kf, a, xs):
  match p:
    case Pm.Prim.flt{+f}:
      By.maybe.of(F32.Flo, Fc.Flt.flo(f), m => @ha3: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs), +hm => ha3 => arith.no(Ok(ds, k, kf, a, xs), a, ha3), +o => +hm => ha3 => By.bool.of(F32.Flo.is_two(o), two => @ha2: {Fc.Arith.flo.of(two, o) == Some{a} : Maybe<&2, Fc.Arith>} -> Ok(ds, k, kf, a, xs), g => ha2 => (+e2 = {arith.inj(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, ha2) : {Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}} == a : Fc.Arith}}; %e2 : Ok(ds, k, kf, _, xs); a.flo.two(o, ds, k, kf, (%Cf.def.is(f, o, hm) : Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{_}); h : Ps.Is(Bd.Defs.of(ds), k, Cf.P(o))), xs, g, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, e2) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}, Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs))))), +g => ha2 => (+e2 = {arith.inj(Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, ha2) : {Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}} == a : Fc.Arith}}; %e2 : Ok(ds, k, kf, _, xs); one(xs, Nt.Num.word{32n}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, a, e2) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, xs))), ys15 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, ys15), x15 => gx15 => Vn.word.use(32n, x15, gx15, z15 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{32n}], Fc.Does.prim{Nt.Prim.f32{o}}}, [z15]), a16 => (D.K.word(32n, F32.Flo.run(o, a16, a16)), Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Cd.Val>, m3 => Nu.Num.val(m3), Nt.Prim.run(Nt.Prim.f32{o}, Nt.Number.word{32n, a16}, Nt.Number.word{32n, a16}), Some{Nt.Number.word{32n, F32.Flo.run(o, a16, a16)}}, Cf.run(False{}, o, a16, a16, g)), Cf.one(o, ds, k, kf, (%Cf.def.is(f, o, hm) : Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.flt{_}); h : Ps.Is(Bd.Defs.of(ds), k, Cf.P(o))), a16, g))))))(ha3))(ha)
    case Pm.Prim.nat_add{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_add(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_add{}}}, xs))))
    case Pm.Prim.nat_sub{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_sub(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_sub{}}}, xs))))
    case Pm.Prim.nat_mul{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_mul(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_mul{}}}, xs))))
    case Pm.Prim.nat_double{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.nat{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, xs))), ys => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, ys), x => gx => Vn.nat.use(x, gx, z => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.nat_double{}}}, [z]), a2 => (D.K.nat(Nat.double(a2)), {==}, Pr.k.nat_double(ds, k, kf, h, a2))))
    case Pm.Prim.nat_cmp{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.cmp{}}, xs))))
    case Pm.Prim.nat_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))))
    case Pm.Prim.nat_is_ne{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_ne(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs))))
    case Pm.Prim.nat_is_lt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_lt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs))))
    case Pm.Prim.nat_is_le{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_le(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs))))
    case Pm.Prim.nat_is_gt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_gt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs))))
    case Pm.Prim.nat_is_ge{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_is_ge(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs))))
    case Pm.Prim.nat_min{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_min(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.min{}}, xs))))
    case Pm.Prim.nat_max{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_max(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.max{}}, xs))))
    case Pm.Prim.word_cmp{}:
      +e = {arith.inj(Fc.Arith.word{Fc.Does.cmp{}}, a, ha) : {Fc.Arith.word{Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.word_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith.word{Fc.Does.cmp{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith.word{Fc.Does.cmp{}}, xs))))
    case Pm.Prim.word_to_nat{}:
      +e = {arith.inj(Fc.Arith.nat{}, a, ha) : {Fc.Arith.nat{} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      {\{Nil: +hx2 => K1.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Nil{}), hx2); \{Con: \{Nt.Number.nat: +m2 => +ys14 => +hx2 => one(ys14, Nt.Num.word{m2}, hx2, zs => Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.nat{m2}, zs}), x14 => gx14 => Vn.word.use(m2, x14, gx14, z14 => Ok(ds, k, kf, Fc.Arith.nat{}, [Nt.Number.nat{m2}, z14]), a15 => (D.K.nat(Word.to_nat(m2, a15)), Nu.r.word_to_nat(m2, a15), Pr.k.word_to_nat(ds, k, kf, h, m2, a15)))); \{Nt.Number.u32: +w1605 => +w1606 => +hx2 => K1.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.u32{w1605}, w1606}), hx2); \{Nt.Number.word: +w1607 => +w1608 => +w1609 => +hx2 => K1.ff(Ok(ds, k, kf, Fc.Arith.nat{}, Con{Nt.Number.word{w1607, w1608}, w1609}), hx2); \{}}}}; \{}}} : @xs2: List<&2, Nt.Number> -> @+hx2: K1.Yes(Nu.Arith.fits(Fc.Arith.nat{}, xs2)) -> Ok(ds, k, kf, Fc.Arith.nat{}, xs2)}(xs, (%Equal.sym(Fc.Arith, Fc.Arith.nat{}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith.nat{}, xs))))
    case Pm.Prim.u32_add{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_add(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_add{}}}, xs))))
    case Pm.Prim.u32_sub{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_sub(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_sub{}}}, xs))))
    case Pm.Prim.u32_mul{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_mul(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mul{}}}, xs))))
    case Pm.Prim.u32_and{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_and(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_and{}}}, xs))))
    case Pm.Prim.u32_or{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_or(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_or{}}}, xs))))
    case Pm.Prim.u32_xor{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_xor(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_xor{}}}, xs))))
    case Pm.Prim.u32_not{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, xs))), ys2 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, ys2), x2 => gx2 => Vn.u32.use(x2, gx2, z2 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_not{}}}, [z2]), a3 => (D.K.u32(U32.not(U32{a3})), {==}, Pr.k.u32_not(ds, k, kf, h, U32{a3}))))
    case Pm.Prim.u32_inc{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, xs))), ys3 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, ys3), x3 => gx3 => Vn.u32.use(x3, gx3, z3 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_inc{}}}, [z3]), a4 => (D.K.u32(U32.inc(U32{a4})), {==}, Pr.k.u32_inc(ds, k, kf, h, U32{a4}))))
    case Pm.Prim.u32_shl{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, xs))), ys4 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, ys4), x4 => gx4 => Vn.u32.use(x4, gx4, z4 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shl{}}}, [z4]), a5 => (D.K.u32(U32.shl(U32{a5})), {==}, Pr.k.u32_shl(ds, k, kf, h, U32{a5}))))
    case Pm.Prim.u32_shr{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, xs))), ys5 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, ys5), x5 => gx5 => Vn.u32.use(x5, gx5, z5 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_shr{}}}, [z5]), a6 => (D.K.u32(U32.shr(U32{a6})), {==}, Pr.k.u32_shr(ds, k, kf, h, U32{a6}))))
    case Pm.Prim.u32_shln{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shln(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shln{}}}, xs))))
    case Pm.Prim.u32_shrn{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_shrn(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_shrn{}}}, xs))))
    case Pm.Prim.u32_cmp{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_cmp(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.cmp{}}, xs))))
    case Pm.Prim.u32_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))))
    case Pm.Prim.u32_is_ne{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_ne(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.eq{}, False{}, True{}}}, xs))))
    case Pm.Prim.u32_is_lt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_lt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, False{}}}, xs))))
    case Pm.Prim.u32_is_le{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_le(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, True{}}}, xs))))
    case Pm.Prim.u32_is_gt{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_gt(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, True{}, False{}}}, xs))))
    case Pm.Prim.u32_is_ge{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_is_ge(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.rel{Nt.Rel.lt{}, False{}, True{}}}, xs))))
    case Pm.Prim.u32_is_zero{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, xs))), ys6 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, ys6), x6 => gx6 => Vn.u32.use(x6, gx6, z6 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.zero{}}, [z6]), a7 => (D.K.bool(U32.is_zero(U32{a7})), Nu.r.u32_is_zero(U32{a7}), Pr.k.u32_is_zero(ds, k, kf, h, U32{a7}))))
    case Pm.Prim.u32_min{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_min(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.min{}}, xs))))
    case Pm.Prim.u32_max{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_max(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.max{}}, xs))))
    case Pm.Prim.u32_to_nat{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, xs))), ys7 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, ys7), x7 => gx7 => Vn.u32.use(x7, gx7, z7 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_to_nat{}}}, [z7]), a8 => (D.K.nat(U32.to_nat(U32{a8})), {==}, Pr.k.u32_to_nat(ds, k, kf, h, U32{a8}))))
    case Pm.Prim.u32_popcount{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, xs))), ys8 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, ys8), x8 => gx8 => Vn.u32.use(x8, gx8, z8 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}}, [z8]), a9 => (D.K.nat(U32.popcount(U32{a9})), {==}, Pr.k.u32_popcount(ds, k, kf, h, U32{a9}))))
    case Pm.Prim.u32_ctz{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, xs))), ys9 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, ys9), x9 => gx9 => Vn.u32.use(x9, gx9, z9 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}}, [z9]), a10 => (D.K.nat(U32.ctz(U32{a10})), {==}, Pr.k.u32_ctz(ds, k, kf, h, U32{a10}))))
    case Pm.Prim.u32_log2{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, xs))), ys10 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, ys10), x10 => gx10 => Vn.u32.use(x10, gx10, z10 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_count{Nt.Count.log{}}}}, [z10]), a11 => (D.K.nat(U32.log2(U32{a11})), {==}, Pr.k.u32_log2(ds, k, kf, h, U32{a11}))))
    case Pm.Prim.u32_from_nat{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.nat{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, xs))), ys11 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, ys11), x11 => gx11 => Vn.nat.use(x11, gx11, z11 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.nat{}], Fc.Does.prim{Nt.Prim.u32_from_nat{}}}, [z11]), a12 => (D.K.u32(U32.from_nat(a12)), {==}, Pr.k.u32_from_nat(ds, k, kf, h, a12))))
    case Pm.Prim.byte_is_eq{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, ha) : {Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.byte_is_eq(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}, Nt.Num.word{8n}], Fc.Does.rel{Nt.Rel.eq{}, False{}, False{}}}, xs))))
    case Pm.Prim.byte_from_u32{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.u32{}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, xs))), ys12 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, ys12), x12 => gx12 => Vn.u32.use(x12, gx12, z12 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_fit{8n}}}, [z12]), a13 => (D.K.word(8n, Sd.Byte.from_u32(U32{a13})), Equal.cong(Word(8n), Maybe<&2, Cd.Val>, w => Some{D.K.word(8n, w)}, Sd.Word.resize(32n, 8n, a13), Sd.Word.low(8n, 24n, a13), W.resize.low(8n, 24n, a13)), Pr.k.byte_from_u32(ds, k, kf, h, U32{a13}))))
    case Pm.Prim.byte_to_u32{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, a, ha) : {Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      one(xs, Nt.Num.word{8n}, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, xs))), ys13 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, ys13), x13 => gx13 => Vn.word.use(8n, x13, gx13, z13 => Ok(ds, k, kf, Fc.Arith{[Nt.Num.word{8n}], Fc.Does.prim{Nt.Prim.word_u32{8n}}}, [z13]), a14 => (D.K.u32(Sd.Byte.to_u32(a14)), Equal.cong(Word(32n), Maybe<&2, Cd.Val>, w2 => Some{D.K.u32(U32{w2})}, Sd.Word.resize(8n, 32n, a14), Sd.Word.pad(8n, 24n, a14), W.resize.pad(8n, 24n, a14)), Pr.k.byte_to_u32(ds, k, kf, h, a14))))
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
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_and{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_or{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_xor{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_shl_put{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shl{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_shr_pad{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_shr{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_cmp_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.word_inc{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_adc{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_add{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_sub{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_mul_go{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_mul{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_low{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.word_pad{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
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
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.u32_div_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_div_if{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_div{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_div(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_div{}}}, xs))))
    case Pm.Prim.u32_mod_fin{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_mod_if{}:
      arith.no(Ok(ds, k, kf, a, xs), a, ha)
    case Pm.Prim.u32_mod{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, a, ha) : {Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.u32_mod(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.u32{}, Nt.Num.u32{}], Fc.Does.prim{Nt.Prim.u32_mod{}}}, xs))))
    case Pm.Prim.nat_divmod_go{}:
      form.no(p, Ok(ds, k, kf, a, xs), a, xs, ha, hx)
    case Pm.Prim.nat_divmod{}:
      +e = {arith.inj(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, a, ha) : {Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}} == a : Fc.Arith}}
      %e : Ok(ds, k, kf, _, xs)
      a.nat_divmod(ds, k, kf, h, xs, (%Equal.sym(Fc.Arith, Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, a, e) : K1.Yes(Nu.Arith.fits(_, xs)); hx : K1.Yes(Nu.Arith.fits(Fc.Arith{[Nt.Num.nat{}, Nt.Num.nat{}], Fc.Does.divmod{}}, xs))))

# all flags are False{}
def live(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.not(d) && live(rest)

def no.Yes(-p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, ha: {None{} == Some{a} : Maybe<&2, Fc.Arith>}) -> K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns)))):
  arith.no(K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns)))), a, ha)


# the arguments of a primitive are live
def all.live(p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>, -a: Fc.Arith, ha: {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>}) -> K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(p, ns)), G.tm(p, ns)))):
  match p:
    case Pm.Prim.flt{+f}:
      -t1 = K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{f}, ns)), G.tm(Pm.Prim.flt{f}, ns))))
      By.maybe.of(F32.Flo, Fc.Flt.flo(f), m => @ha2: {Fc.Arith.flo(m) == Some{a} : Maybe<&2, Fc.Arith>} -> t1, hm => ha2 => arith.no(t1, a, ha2), +o => hm => ha2 => (%Equal.sym(Pm.Flt, f, Cf.Def(o), Cf.def.is(f, o, hm)) : K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(Pm.Prim.flt{_}, ns)), G.tm(Pm.Prim.flt{_}, ns)))); {\{F32.Flo.add: {==}; \{F32.Flo.sub: {==}; \{F32.Flo.mul: {==}; \{F32.Flo.div: {==}; \{F32.Flo.sqrt: {==}; \{F32.Flo.floor: {==}; \{F32.Flo.ceil: {==}; \{F32.Flo.trunc: {==}; \{F32.Flo.convert: {==}; \{}}}}}}}}}} : @o2: F32.Flo -> K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(G.tm(Cf.P(o2), ns)), G.tm(Cf.P(o2), ns))))}(o)))(ha)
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
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_and{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_or{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_xor{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_cmp{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_full_add{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_pick{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.cmp_is_eq{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.cmp_is_lt{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.cmp_is_le{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.cmp_is_gt{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.cmp_is_ge{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_zero{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_not{}:
      {==}
    case Pm.Prim.word_and{}:
      {==}
    case Pm.Prim.word_or{}:
      {==}
    case Pm.Prim.word_xor{}:
      {==}
    case Pm.Prim.word_shl_put{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_shl{}:
      {==}
    case Pm.Prim.word_shr_pad{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_shr{}:
      {==}
    case Pm.Prim.word_cmp_fin{}:
      no.Yes(p, ns, a, ha)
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
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_lit1{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_lit_5{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_lit_3{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_lit_f{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_lit_01{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.bool_to_u32{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_log2_go{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_shl_out_con{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.word_shl_out{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_divmod_go_fin{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_divmod_go_shl{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_divmod_go_rec{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_divmod_go{}:
      {==}
    case Pm.Prim.u32_div_fin{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_div_if{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_div{}:
      {==}
    case Pm.Prim.u32_mod_fin{}:
      no.Yes(p, ns, a, ha)
    case Pm.Prim.u32_mod_if{}:
      no.Yes(p, ns, a, ha)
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
  Sigma<&2, &2, Pm.Prim, p => K1.P2(Ps.Is(Bd.Defs.of(ds), k, p), {Fc.Arith.of(p) == Some{a} : Maybe<&2, Fc.Arith>})>

def prim.of(m: Maybe<&2, Pm.Prim>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -a: Fc.Arith, e: {Pm.Prims.at(Bd.Defs.of(ds), k) == m : Maybe<&2, Pm.Prim>}, h: {Maybe.bind(&2, Pm.Prim, Fc.Arith, m, q => Fc.Arith.of(q)) == Some{a} : Maybe<&2, Fc.Arith>}) -> Prim.is(ds, k, a):
  match m:
    case Some{+p}:
      (p, e, h)
    case None{}:
      arith.no(Prim.is(ds, k, a), a, h)

def arith.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, f: Df.Found<ds, k>) ->
  K1.P2(Prim.is(ds, k, a), K1.Yes(live(Fc.Info.args(Some{i})))):
  match f:
    case Df.Found.none{_, g}:
      Df.info.no(K1.P2(Prim.is(ds, k, a), K1.Yes(live(Fc.Info.args(Some{i})))), i, (%g : {_ == Some{i} : Maybe<&2, Fc.Info>}; h))
    case Df.Found.def{+v, +b, _, g}:
      -t3 = K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(v), v)))
      +j = Df.info(ds, k, v)
      +ij = {Df.info.inj(j, i, (%g : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)) : {j == i : Fc.Info}}
      +hp = {prim.of(Pm.Prims.at(Bd.Defs.of(ds), k), ds, k, a, {==}, (%Equal.sym(Fc.Info, j, i, ij) : {Info.arith(_) == Some{a} : Maybe<&2, Fc.Arith>}; ha : {Info.arith(j) == Some{a} : Maybe<&2, Fc.Arith>})) : Prim.is(ds, k, a)}
      %ij : K1.P2(Prim.is(ds, k, a), K1.Yes(live(Fc.Info.args(Some{_}))))
      (hp, {\{Tuple: +p => \{Tuple: hp2 => ha2 => {\{Tuple: ok => \{Tuple: +ns2 => hb => (+t1 = G.tm(p, Con{Te.name.ren(k), ns2}); +t2 = Pm.Term.ren(Pm.Px.ren(Pm.Px.of(k)), t1); (%Fw.some.inj(t2, v, (%hb : {_ == Some{v} : Maybe<Bk.Term>}; b)) : K1.Yes(live(Fc.Def.args(Nv.Term.is_fun(_), _))); %Equal.sym(List<&2, Bool>, Fc.Def.args(Nv.Term.is_fun(t2), t2), Fc.Def.args(Nv.Term.is_fun(t1), t1), Pr.args.ren(Pm.Px.ren(Pm.Px.of(k)), ok, t1)) : K1.Yes(live(_)); all.live(p, Con{Te.name.ren(k), ns2}, a, ha2))); \{}}; \{}} : @h2: Pr.Has(ds, k, p) -> t3}(Pr.has(ds, k, p, hp2)); \{}}; \{}} : @h3: Prim.is(ds, k, a) -> t3}(hp))

# FACT 1d: Build says that the def k is the arithmetic a. On numbers xs of the kinds that a
# asks for, K's call of k gives the value that the optimizer computes
def arith(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, +xs: List<&2, Nt.Number>, +hx: K1.Yes(Nu.Arith.fits(a, xs)), +kf: List<&2, Cd.Frame>) -> Ok(ds, k, kf, a, xs):
  {\{Tuple: p => \{Tuple: hp => ha2 => all(p, ds, k, kf, a, xs, hp, ha2, hx); \{}}; \{}} : @h2: Prim.is(ds, k, a) -> Ok(ds, k, kf, a, xs)}(K1.p2.fst(Prim.is(ds, k, a), K1.Yes(live(Fc.Info.args(Some{i}))), arith.found(ds, k, i, h, a, ha, Df.found(ds, k))))

# FACT 1d: and all its arguments are live
def arith.live(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}) -> K1.Yes(live(Fc.Info.args(Some{i}))):
  K1.p2.snd(Prim.is(ds, k, a), K1.Yes(live(Fc.Info.args(Some{i}))), arith.found(ds, k, i, h, a, ha, Df.found(ds, k)))

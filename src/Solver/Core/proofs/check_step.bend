import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_job.bend as J

# What the steps share
# ====================

# what comes after a function that gives a number
def ran_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -P: Bk.Term -> Data, -Q: Bk.Term -> Data, -G: Type, x: St.Ran<c, w, m, r, P, Q>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+t: U32 -> @+T: Bk.Term -> @+e: {r == (St.st(m2), t) : S.St & U32} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> ->
    @+pt: St.Is(c, w2, t, T) -> @+ol: St.Older(c, t) -> @+p: P(T) -> @+q: St.May<m2, Q(T)> -> G
) -> G:
  match x:
    case St.Ran{w2, +m2, +t, +T, +e, +ok, +la, +pt, +ol, +p, +q}:
      k(w2, m2, t, T, e, ok, la, pt, ol, p, q)

# and after one that gives an answer
def said_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -Q: Data, -G: Type, x: St.Said<c, w, m, r, Q>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+b: Bool -> @+e: {r == (St.st(m2), b) : S.St & Bool} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> -> @+q: St.If<b, St.May<m2, Q>> -> G
) -> G:
  match x:
    case St.Said{w2, +m2, +b, +e, +ok, +la, +q}:
      k(w2, m2, b, e, ok, la, q)

def if_get(-Q: Data, h: St.If<True{}, Q>) -> Q:
  match h:
    case St.If.no{e}:
      K.ft(Q, e)
    case St.If.yes{q}:
      q

# The terms that each book has
# ----------------------------

def first_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -t: U32, -T: Bk.Term, p: St.Is(c, St.Ctx.w0(c), t, T)) -> St.Is(c, w, t, T):
  match ok:
    case St.Ok{_, x0, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x0, t, T, p)

def solid(-c: St.Ctx, ba: Sl.Base<c>) -> Fr.Solid(St.Ctx.ds(c)):
  match ba:
    case Sl.Base{so, _, _, _, _}:
      so

def is_t1(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> St.Is(c, w, S.T1(), Th.Term.T1()):
  match ba:
    case Sl.Base{_, t1, _, _, _}:
      first_is(c, w, m, ok, S.T1(), Th.Term.T1(), t1)

def is_t2(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> St.Is(c, w, S.T2(), Th.Term.T2()):
  match ba:
    case Sl.Base{_, _, t2, _, _}:
      first_is(c, w, m, ok, S.T2(), Th.Term.T2(), t2)

def is_qs(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> St.Is(c, w, S.QS(), Bk.Term.Enu{Th.Names.quans()}):
  match ba:
    case Sl.Base{_, _, _, qs, _}:
      first_is(c, w, m, ok, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs)

# a type that needs no value
def closed_ty(-c: St.Ctx, -w: Mg.Rows, -t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), h: Sl.Tight(T), e: {T == J.At(T, Nil{}) : Bk.Term}) -> B.Valued<c, w, t, Nil{}, T>:
  B.Valued{T, Nil{}, pt, Unit{}, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}), e}

def ty_t1(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> B.Valued<c, w, S.T1(), Nil{}, Th.Term.T1()>:
  closed_ty(c, w, S.T1(), Th.Term.T1(), is_t1(c, w, m, ok, ba), {==}, {==})

def ty_t2(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> B.Valued<c, w, S.T2(), Nil{}, Th.Term.T2()>:
  closed_ty(c, w, S.T2(), Th.Term.T2(), is_t2(c, w, m, ok, ba), {==}, {==})

def ty_qs(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> B.Valued<c, w, S.QS(), Nil{}, Bk.Term.Enu{Th.Names.quans()}>:
  closed_ty(c, w, S.QS(), Bk.Term.Enu{Th.Names.quans()}, is_qs(c, w, m, ok, ba), {==}, {==})

# A term to look at
# -----------------

# what holds of T in cx, and what is to follow when its type is found
type ToInfer<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  ToInfer{
    px: B.CxIs(c, w, cx, cs, xs), cv: Su.Covers(T, xs), so: St.May<m, J.Soft<c, cs, J.At(T, xs), Bk.Term.Rfl{}>>,
    back: J.FinT(c, w, m, cs, J.At(T, xs), Q)}

# or when it has the type y
type ToCheck<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T: Bk.Term, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  ToCheck{
    px: B.CxIs(c, w, cx, cs, xs), cv: Su.Covers(T, xs), py: B.ExIs(c, w, y, Y), so: St.May<m, J.Soft<c, cs, J.At(T, xs), Y>>,
    back: J.Fin(w, m, J.Holds(c, cs, J.At(T, xs), Y), Q)}

# the claim P, with the facts Z, shows that X is of the type R, which is t with e
def told(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -cs: FT.Cells(), -X: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: J.FinT(c, w, m, cs, X, Q),
  +t: U32, +e: List<&2, U32>, +R: Bk.Term, pr: B.Valued<c, w, t, e, R>, -Z: Data, so: St.May<m, Z>, -P: Data, f: Z -> P -> Su.Both<FT.Below(FT.Cells.len(cs), R), J.Holds(c, cs, X, R)>
) -> J.Back(w, m, P, Q, t, e):
  w2 => m2 => +la => p =>
    b(w2, m2, t, e, la, J.Inferred{R, B.valued_later(c, w, m, w2, m2, la, t, e, R, pr),
      B.may_two(m2, Z, P, Su.Both<FT.Below(FT.Cells.len(cs), R), J.Holds(c, cs, X, R)>, f, Sl.may_later(w, m, w2, m2, Z, la, so), p)})

# the claim P, with the facts Z, shows G
def shown(
  -w: Mg.Rows, -m: St.M, -G: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: J.Fin(w, m, G, Q), -Z: Data, so: St.May<m, Z>, -P: Data, f: Z -> P -> G
) -> J.Fin(w, m, P, Q):
  w2 => m2 => t => e => +la => p => b(w2, m2, t, e, la, B.may_two(m2, Z, P, G, f, Sl.may_later(w, m, w2, m2, Z, la, so), p))

# G holds now: a result that is not 0 says no more
def shown_now(-w: Mg.Rows, -m: St.M, -G: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: J.Fin(w, m, G, Q), p: St.May<m, G>, -t: U32, -e: List<&2, U32>) -> Q(w, m, t, e):
  b(w, m, t, e, Sl.later_refl(w, m), p)

# Any row
# -------

type AnyRow<-m: St.M, -t: U32> is Data:
  AnyRow{n: U32, a: U32, b: U32, d: U32, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View}}

def any_go(+m: St.M, -t: U32, x: S.Row, e: {S.Row.view(St.st(m), t) == S.View.of((Ar.arr(S.Row, St.M.rows(m)), x), Ar.arr(S.Head, St.M.heads(m)), St.M.mask(m), Ar.arr(S.Weak, St.M.weak(m)), St.M.n(m), St.M.g(m), St.M.new(m), St.M.left(m), St.wo(St.M.w(m))) : S.View}) -> AnyRow<m, t>:
  match x:
    case S.Row{+n, +a, +b, +d, _}:
      AnyRow{n, a, b, d, Equal.trans(S.View, S.Row.view(St.st(m), t),
        S.View{S.St{Ar.arr(S.Row, St.M.rows(m)), Ar.arr(S.Head, St.M.heads(m)), St.M.mask(m), Ar.arr(S.Weak, St.M.weak(m)), St.M.n(m), St.M.g(m), St.M.new(m), St.M.left(m), St.wo(St.M.w(m))}, n, a, b, d},
        S.View{St.st(m), n, a, b, d}, e, St.view_st(m, n, a, b, d))}

def any_row(+m: St.M, +t: U32) -> AnyRow<m, t>:
  any_go(m, t, P.At(S.Row, St.M.rows(m), S.Ref.at(t)), St.view_go(m, t))


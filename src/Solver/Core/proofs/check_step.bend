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
import ./store_bits.bend as SB
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_job.bend as J
import ./check_rules.bend as R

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

# Below a level, and the values that are there
# --------------------------------------------

def len(xs: List<&2, Bk.Term>) -> Nat:
  List.length(&2, Bk.Term, xs)

# the body F with the value x
def low_body(+F: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>, +l: Nat, hF: FT.Below(l, Ev.Term.subst(F, xs, 1n)), hx: FT.Below(1n+l, x)) -> FT.Below(1n+l, J.At(F, Con{x, xs})):
  %Equal.sym(Bk.Term, J.At(F, Con{x, xs}), Ev.Term.inst(Ev.Term.subst(F, xs, 1n), x), R.body_is(F, x, xs)) : FT.Below(1n+l, _)
  Fr.below_inst(Ev.Term.subst(F, xs, 1n), x, 1n+l, FT.below_more(l, Ev.Term.subst(F, xs, 1n), hF), hx)

# the soft facts under a new variable of the type D
def soft_bind(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +D: Bk.Term, +F: Bk.Term, +Y: Bk.Term, g: FT.Good(St.Ctx.ds(c), cs), bD: FT.Below(FT.Cells.len(cs), D), bF: FT.Below(FT.Cells.len(cs), Ev.Term.subst(F, xs, 1n)), bY: FT.Below(1n+FT.Cells.len(cs), Y)) ->
  J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y>:
  J.Soft{FT.good_free(St.Ctx.ds(c), cs, FT.Cells.len(cs), {==}, D, bD, g), low_body(F, Fr.Term.free(FT.Cells.len(cs)), xs, FT.Cells.len(cs), bF, Fr.below_free(FT.Cells.len(cs))), bY}

# The kind that a binder asks of its domain
# -----------------------------------------

def kind_ty.at(
  b0: Bool, b1: Bool, -c: St.Ctx, -w: Mg.Rows, -k: U32, -G: Bk.Term, pk: B.Valued<c, w, k, Nil{}, G>, p1: B.Valued<c, w, S.T1(), Nil{}, Th.Term.T1()>, p2: B.Valued<c, w, S.T2(), Nil{}, Th.Term.T2()>
) -> B.Valued<c, w, Ch.Kind.of(SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), k), Nil{},
  Th.Term.kindof(Mg.Quan.of(SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})), G)>:
  match b0 b1:
    case False{} False{}:
      p1
    case True{} False{}:
      pk
    case False{} True{}:
      p2
    case True{} True{}:
      p2

def kind_ty.go(+q: U32, s: SB.Shape2<q>, -c: St.Ctx, -w: Mg.Rows, -k: U32, -G: Bk.Term, pk: B.Valued<c, w, k, Nil{}, G>, p1: B.Valued<c, w, S.T1(), Nil{}, Th.Term.T1()>, p2: B.Valued<c, w, S.T2(), Nil{}, Th.Term.T2()>) ->
  B.Valued<c, w, Ch.Kind.of(q, k), Nil{}, Th.Term.kindof(Mg.Quan.of(q), G)>:
  match s:
    case SB.Shape2{+b0, +b1, +e}:
      %Equal.sym(U32, q, SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : B.Valued<c, w, Ch.Kind.of(_, k), Nil{}, Th.Term.kindof(Mg.Quan.of(_), G)>
      kind_ty.at(b0, b1, c, w, k, G, pk, p1, p2)

def kind_ty(+q: U32, hq: B.IsQuan(q), -c: St.Ctx, -w: Mg.Rows, -k: U32, -G: Bk.Term, pk: B.Valued<c, w, k, Nil{}, G>, p1: B.Valued<c, w, S.T1(), Nil{}, Th.Term.T1()>, p2: B.Valued<c, w, S.T2(), Nil{}, Th.Term.T2()>) ->
  B.Valued<c, w, Ch.Kind.of(q, k), Nil{}, Th.Term.kindof(Mg.Quan.of(q), G)>:
  kind_ty.go(q, Cd.quan_shape(q, hq), c, w, k, G, pk, p1, p2)

# and it has no variable of a higher level
def kindof_low(q: Bk.Quan, -G: Bk.Term, -l: Nat, h: FT.Below(l, G)) -> FT.Below(l, Th.Term.kindof(q, G)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      {==}

# After a tick
# ------------

def infer_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: ToInfer<c, w, m, cx, cs, xs, T, Q>
) -> ToInfer<c, w2, m2, cx, cs, xs, T, Q>:
  match u:
    case ToInfer{px, cv, so, back}:
      ToInfer{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), cv, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(T, xs), Bk.Term.Rfl{}>, la, so), J.fint_later(c, w, m, w2, m2, la, cs, J.At(T, xs), Q, back)}

def check_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: ToCheck<c, w, m, cx, y, cs, xs, T, Y, Q>
) -> ToCheck<c, w2, m2, cx, y, cs, xs, T, Y, Q>:
  match u:
    case ToCheck{px, cv, py, so, back}:
      ToCheck{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), cv, B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(T, xs), Y>, la, so),
        J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(T, xs), Y), Q, back)}

def not_not(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

# a step that goes on has room for one binder more
def not_deep(b: Bool, +cx: Ch.Cx, h: {Bool.or(b, Ch.Cx.is_deep(cx)) == False{} : Bool}) -> {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}, h)
    case False{}:
      not_not(U32.is_lt(Ch.Cx.l(cx), S.LEVELS()), h)

# An answer of yes or no
# ----------------------

def answered.if(b0: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -P0: Data, x: St.If<b0, St.May<m, P0>>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: J.Fin(w, m, P0, Q)) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), Bool.pick(U32, b0, 1, 0), Nil{}}, Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), 1, Nil{}}, Q, J.JobIs.done{1, Nil{}, {==}, J.nz_yes(1, Q(w, m, 1, Nil{}), shown_now(w, m, P0, Q, b, if_get(St.May<m, P0>, x), 1, Nil{}))})

def answered(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -P0: Data, p: St.Said<c, w, m, r, P0>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: J.Fin(w, m, P0, Q)) -> J.Stepped<c, w, m, Ch.Job.is(r), Q>:
  match p:
    case St.Said{w2, +m2, +b0, er, ok, +la, x}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b0), er) : J.Stepped<c, w, m, Ch.Job.is(_), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.done{St.st(m2), Bool.pick(U32, b0, 1, 0), Nil{}}, Q, answered.if(b0, c, w2, m2, ok, P0, x, Q, J.fin_later(w, m, w2, m2, la, P0, Q, b)))

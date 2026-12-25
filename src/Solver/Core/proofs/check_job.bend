import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B

# What a job stands for
# =====================
#
# A job has a result (the state, a number t and values e). When t is not 0, Q of it holds. A job says what
# it still has to show, and has a function (back) from that to Q: so the caller of a job chooses Q, and each step gives
# a job with the same Q.

# Claims
# ------

# S is of the type Y in the cells cs: each free variable of a level of cs is an index
def Holds(-c: St.Ctx, -cs: FT.Cells(), -X: Bk.Term, -Y: Bk.Term) -> Data:
  TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), X, 0n), FT.Bd(FT.Cells.len(cs), Y, 0n)>

type Soft<-c: St.Ctx, -cs: FT.Cells(), -X: Bk.Term, -Y: Bk.Term> is Data:
  Soft{g: FT.Good(St.Ctx.ds(c), cs), x: FT.Below(FT.Cells.len(cs), X), y: FT.Below(FT.Cells.len(cs), Y)}

# T with the values xs
def At(T: Bk.Term, xs: List<&2, Bk.Term>) -> Bk.Term:
  Ev.Term.subst(T, xs, 0n)

# t in cx is to have the type y
type Asks<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -t: U32, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T: Bk.Term, -Y: Bk.Term> is Data:
  Asks{
    px: B.CxIs(c, w, cx, cs, xs), pt: St.Is(c, w, t, T), cv: Su.Covers(T, xs), py: B.ExIs(c, w, y, Y),
    so: St.May<m, Soft<c, cs, At(T, xs), Y>>}

# t with e is a type of X
type Inferred<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -e: List<&2, U32>, -cs: FT.Cells(), -X: Bk.Term> is Data:
  Inferred{R: Bk.Term, pr: B.Valued<c, w, t, e, R>, so: St.May<m, Su.Both<FT.Below(FT.Cells.len(cs), R), Holds(c, cs, X, R)>>}

# the parts of a motive: H is the type of its equation
type Motived<-c: St.Ctx, -cs: FT.Cells(), -R: Bk.Term, -P: Bk.Term, -F: Bk.Term, -A: Bk.Term, -D: Bk.Term, -T: Bk.Term, -H: Bk.Term, -Y: Bk.Term> is Data:
  Motived{
    s: Soft<c, cs, Bk.Term.Rwt{R, P, F}, Y>, ba: FT.Below(FT.Cells.len(cs), A), bd: FT.Below(FT.Cells.len(cs), D), bt: FT.Below(FT.Cells.len(cs), T),
    eh: {H == Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), T} : Bk.Term}, pr: Holds(c, cs, R, Bk.Term.Eql{A, D, T})}

# What follows
# ------------

# P, in a state after m, is enough for Q of the result t with e
def Back(-w: Mg.Rows, -m: St.M, -P: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, -t: U32, -e: List<&2, U32>) -> Type:
  @-w2: Mg.Rows -> @-m2: St.M -> @la: St.Later<w, m, w2, m2> -> @p: St.May<m2, P> -> Q(w2, m2, t, e)

# for any result
def Fin(-w: Mg.Rows, -m: St.M, -P: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> Type:
  @-w2: Mg.Rows -> @-m2: St.M -> @-t: U32 -> @-e: List<&2, U32> -> @la: St.Later<w, m, w2, m2> -> @p: St.May<m2, P> -> Q(w2, m2, t, e)

def FinT(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cs: FT.Cells(), -X: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> Type:
  @-w2: Mg.Rows -> @-m2: St.M -> @-t: U32 -> @-e: List<&2, U32> -> @la: St.Later<w, m, w2, m2> -> @p: Inferred<c, w2, m2, t, e, cs, X> -> Q(w2, m2, t, e)

type NZ<-t: U32, -P: Data> is Data:
  NZ.no{e: {t == 0 : U32}}
  NZ.yes{p: P}

def nz_yes(-t: U32, -P: Data, p: P) -> NZ<t, P>:
  NZ.yes{p}

type JobIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  JobIs.done{t: U32, e: List<&2, U32>, ej: {j == Ch.Job.done{St.st(m), t, e} : Ch.Job}, q: NZ<t, Q(w, m, t, e)>}
  JobIs.infer{
    cx: Ch.Cx, t: U32, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, ej: {j == Ch.Job.infer{St.st(m), cx, t} : Ch.Job},
    px: B.CxIs(c, w, cx, cs, xs), pt: St.Is(c, w, t, T), cv: Su.Covers(T, xs), so: St.May<m, Soft<c, cs, At(T, xs), Bk.Term.Rfl{}>>,
    back: FinT(c, w, m, cs, At(T, xs), Q)}
  JobIs.check{
    cx: Ch.Cx, t: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, Y: Bk.Term, ej: {j == Ch.Job.check{St.st(m), cx, t, y} : Ch.Job},
    p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>, back: Fin(w, m, Holds(c, cs, At(T, xs), Y), Q)}
  JobIs.any{
    cx: Ch.Cx, t: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, Y: Bk.Term, ej: {j == Ch.Job.any{St.st(m), cx, t, y} : Ch.Job},
    p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>, back: Fin(w, m, Holds(c, cs, At(T, xs), Y), Q)}
  JobIs.both{
    cx: Ch.Cx, t: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, Y: Bk.Term,
    cx2: Ch.Cx, t2: U32, y2: Ch.Ex, cs2: FT.Cells(), xs2: List<&2, Bk.Term>, T2: Bk.Term, Y2: Bk.Term,
    ej: {j == Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2} : Ch.Job},
    p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>, p2: Asks<c, w, m, cx2, t2, y2, cs2, xs2, T2, Y2>,
    back: Fin(w, m, Su.Both<Holds(c, cs, At(T, xs), Y), Holds(c, cs2, At(T2, xs2), Y2)>, Q)}
  JobIs.one{
    cx: Ch.Cx, t: U32, y: Ch.Ex, r: U32, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, Y: Bk.Term, ej: {j == Ch.Job.one{St.st(m), cx, t, y, r} : Ch.Job},
    p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>, back: Back(w, m, Holds(c, cs, At(T, xs), Y), Q, r, Nil{})}
  JobIs.give{
    cx: Ch.Cx, t: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, T: Bk.Term, Y: Bk.Term,
    cx2: Ch.Cx, t2: U32, y2: Ch.Ex, cs2: FT.Cells(), xs2: List<&2, Bk.Term>, T2: Bk.Term, Y2: Bk.Term, r: U32, e: List<&2, U32>,
    ej: {j == Ch.Job.give{St.st(m), cx, t, y, cx2, t2, y2, r, e} : Ch.Job},
    p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>, p2: Asks<c, w, m, cx2, t2, y2, cs2, xs2, T2, Y2>,
    back: Back(w, m, Su.Both<Holds(c, cs, At(T, xs), Y), Holds(c, cs2, At(T2, xs2), Y2)>, Q, r, e)}
  JobIs.eql{
    cx: Ch.Cx, a: U32, b: U32, t: U32, cs: FT.Cells(), xs: List<&2, Bk.Term>, A: Bk.Term, D: Bk.Term, T: Bk.Term, ej: {j == Ch.Job.eql{St.st(m), cx, a, b, t} : Ch.Job},
    px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), pt: St.Is(c, w, t, T), cv: Su.Covers(Bk.Term.Eql{A, D, T}, xs),
    so: St.May<m, Soft<c, cs, At(Bk.Term.Eql{A, D, T}, xs), Bk.Term.Rfl{}>>, back: FinT(c, w, m, cs, At(Bk.Term.Eql{A, D, T}, xs), Q)}
  JobIs.call{
    cx: Ch.Cx, q: U32, f: U32, x: U32, cs: FT.Cells(), xs: List<&2, Bk.Term>, F: Bk.Term, X: Bk.Term, ej: {j == Ch.Job.call{St.st(m), cx, q, f, x} : Ch.Job},
    hq: B.IsQuan(q), px: B.CxIs(c, w, cx, cs, xs), pf: St.Is(c, w, f, F), pa: St.Is(c, w, x, X), cv: Su.Covers(Bk.Term.App{Mg.Quan.of(q), F, X}, xs),
    so: St.May<m, Soft<c, cs, At(Bk.Term.App{Mg.Quan.of(q), F, X}, xs), Bk.Term.Rfl{}>>, back: FinT(c, w, m, cs, At(Bk.Term.App{Mg.Quan.of(q), F, X}, xs), Q)}
  # F, on what x is, has the type K
  JobIs.arg{
    cx: Ch.Cx, x: U32, named: Bool, d: U32, k: U32, e: List<&2, U32>, cs: FT.Cells(), xs: List<&2, Bk.Term>, q: Bk.Quan, F: Bk.Term, X: Bk.Term, D: Bk.Term, K: Bk.Term,
    ej: {j == Ch.Job.arg{St.st(m), cx, x, named, d, k, e} : Ch.Job},
    px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, x, X), cv: Su.Covers(X, xs), pd: B.Valued<c, w, d, e, D>, pk: B.AtIs<c, w, named, k, e, K>,
    so: St.May<m, Su.Both<Soft<c, cs, At(X, xs), D>, Su.Both<FT.Below(FT.Cells.len(cs), K), Holds(c, cs, F, Bk.Term.All{q, D, K})>>>,
    back: FinT(c, w, m, cs, Bk.Term.App{q, F, At(X, xs)}, Q)}
  JobIs.let{
    cx: Ch.Cx, q: U32, v: U32, f: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, V: Bk.Term, F: Bk.Term, Y: Bk.Term,
    ej: {j == Ch.Job.let{St.st(m), cx, q, v, f, y} : Ch.Job},
    ro: {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}, px: B.CxIs(c, w, cx, cs, xs), hq: B.IsQuan(q), pv: St.Is(c, w, v, V), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), py: B.ExIs(c, w, y, Y),
    so: St.May<m, Soft<c, cs, At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>>, back: Fin(w, m, Holds(c, cs, At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y), Q)}
  JobIs.rwt{
    cx: Ch.Cx, r: U32, p: U32, f: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>, R: Bk.Term, P: Bk.Term, F: Bk.Term, Y: Bk.Term,
    ej: {j == Ch.Job.rwt{St.st(m), cx, r, p, f, y} : Ch.Job},
    ro: {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}, px: B.CxIs(c, w, cx, cs, xs), pr: St.Is(c, w, r, R), pp: St.Is(c, w, p, P), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Rwt{R, P, F}, xs), py: B.ExIs(c, w, y, Y),
    so: St.May<m, Soft<c, cs, At(Bk.Term.Rwt{R, P, F}, xs), Y>>, back: Fin(w, m, Holds(c, cs, At(Bk.Term.Rwt{R, P, F}, xs), Y), Q)}
  JobIs.motive{
    cx: Ch.Cx, cx2: Ch.Cx, p: U32, f: U32, r: U32, a: U32, b: U32, y: Ch.Ex, cs: FT.Cells(), xs: List<&2, Bk.Term>,
    R: Bk.Term, P: Bk.Term, F: Bk.Term, Y: Bk.Term, A: Bk.Term, D: Bk.Term, T: Bk.Term, H: Bk.Term,
    ej: {j == Ch.Job.motive{St.st(m), cx, cx2, p, f, r, a, b, y} : Ch.Job},
    px: B.CxIs(c, w, cx, cs, xs), pr: St.Is(c, w, r, R), pp: St.Is(c, w, p, P), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Rwt{R, P, F}, xs), py: B.ExIs(c, w, y, Y),
    pa: St.Is(c, w, a, A), ta: Sl.Tight(A), pb: St.Is(c, w, b, D), tb: Sl.Tight(D),
    px2: B.CxIs(c, w, cx2, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), T}, cs}}, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}),
    so: St.May<m, Motived<c, cs, At(R, xs), Ev.Term.subst(P, xs, 2n), At(F, xs), A, D, T, H, Y>>, back: Fin(w, m, Holds(c, cs, At(Bk.Term.Rwt{R, P, F}, xs), Y), Q)}

# Results and steps
# -----------------

type Res<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -g: Ch.Got, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Data:
  Res{
    -w2: Mg.Rows, m2: St.M, t: U32, e: List<&2, U32>, eg: {g == Ch.Got{St.st(m2), t, e} : Ch.Got}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    q: NZ<t, Q(w2, m2, t, e)>}

type Stepped<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Stepped{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, p: JobIs<c, w2, m2, j, Q>}

def step_from(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, p: Stepped<c, w1, m1, j, Q>
) -> Stepped<c, w, m, j, Q>:
  match p:
    case Stepped{w2, m2, ok, l2, p}:
      Stepped{w2, m2, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), p}

def res_from(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -g: Ch.Got, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, p: Res<c, w1, m1, g, Q>
) -> Res<c, w, m, g, Q>:
  match p:
    case Res{w2, m2, t, e, eg, ok, l2, q}:
      Res{w2, m2, t, e, eg, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), q}

# the job p, in the same state
def step(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, p: JobIs<c, w, m, j, Q>) -> Stepped<c, w, m, j, Q>:
  Stepped{w, m, ok, Sl.later_refl(w, m), p}

# no result
def no(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> Stepped<c, w, m, Ch.Job.no(St.st(m)), Q>:
  step(c, w, m, ok, Ch.Job.no(St.st(m)), Q, JobIs.done{0, Nil{}, {==}, NZ.no{{==}}})

# The same later
# --------------

def back_later(-w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -P: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, -t: U32, -e: List<&2, U32>, b: Back(w, m, P, Q, t, e)) -> Back(w1, m1, P, Q, t, e):
  w2 => m2 => l2 => p => b(w2, m2, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), p)

def fin_later(-w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -P: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: Fin(w, m, P, Q)) -> Fin(w1, m1, P, Q):
  w2 => m2 => t => e => l2 => p => b(w2, m2, t, e, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), p)

def fint_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -cs: FT.Cells(), -X: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: FinT(c, w, m, cs, X, Q)) -> FinT(c, w1, m1, cs, X, Q):
  w2 => m2 => t => e => l2 => p => b(w2, m2, t, e, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), p)

def asks_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T: Bk.Term, +Y: Bk.Term,
  p: Asks<c, w, m, cx, t, y, cs, xs, T, Y>
) -> Asks<c, w1, m1, cx, t, y, cs, xs, T, Y>:
  match p:
    case Asks{px, pt, cv, py, so}:
      Asks{B.cx_later(c, w, m, w1, m1, la, cx, cs, xs, px), Sl.is_later(c, w, m, w1, m1, la, t, T, pt), cv, B.ex_later(c, w, m, w1, m1, la, y, Y, py),
        Sl.may_later(w, m, w1, m1, Soft<c, cs, At(T, xs), Y>, la, so)}

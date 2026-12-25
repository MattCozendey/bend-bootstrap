import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su

# What the parts of a job stand for
# =================================

# While there are steps
# ---------------------

def may_yes(-m: St.M, -P: Data, p: P) -> St.May<m, P>:
  St.May.yes{p}

def may_map(-m: St.M, -P: Data, -Q: Data, f: P -> Q, p: St.May<m, P>) -> St.May<m, Q>:
  match p:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p}:
      St.May.yes{f(p)}

def may_two(-m: St.M, -P: Data, -Q: Data, -R: Data, f: P -> Q -> R, p: St.May<m, P>, q: St.May<m, Q>) -> St.May<m, R>:
  match p q:
    case St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{_} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q}:
      St.May.yes{f(p, q)}

def may_three(-m: St.M, -P: Data, -Q: Data, -R: Data, -V: Data, f: P -> Q -> R -> V, p: St.May<m, P>, q: St.May<m, Q>, r: St.May<m, R>) -> St.May<m, V>:
  match p q r:
    case St.May.dead{e} _ _:
      St.May.dead{e}
    case St.May.yes{_} St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{_} St.May.yes{_} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q} St.May.yes{r}:
      St.May.yes{f(p, q, r)}

# Types
# -----

# the quantity q as a row has it
def IsQuan(-q: U32) -> Data:
  {S.Quan.of(q) == q : U32}

# P needs one index more than es has
def Covers1(-P: Bk.Term, -es: List<&2, Bk.Term>) -> Data:
  {Nat.is_le(Mg.Term.loose(P), 1n+List.length(&2, Bk.Term, es)) == True{} : Bool}

# K, which has one index, is the type of a call by its argument
type CodIs<-c: St.Ctx, -w: Mg.Rows, -k: Ch.Cod, -K: Bk.Term> is Data:
  CodIs.at{
    named: Bool, p: U32, e: List<&2, U32>, P: Bk.Term, es: List<&2, Bk.Term>, ek: {k == Ch.Cod.at{named, p, e} : Ch.Cod},
    pp: St.Is(c, w, p, P), pe: Su.Env(c, w, e, es), cv: Covers1(P, es), nm: {Bool.or(named, Mg.Term.lacks(P, 0n)) == True{} : Bool},
    eK: {K == Ev.Term.subst(P, es, 1n) : Bk.Term}}
  CodIs.fst{
    q: U32, r: U32, b: U32, e: List<&2, U32>, k2: Ch.Cod, B: Bk.Term, es: List<&2, Bk.Term>, K2: Bk.Term, ek: {k == Ch.Cod.fst{q, r, b, e, k2} : Ch.Cod},
    hq: IsQuan(q), hr: IsQuan(r), pb: St.Is(c, w, b, B), pe: Su.Env(c, w, e, es), cv: Covers1(B, es), pk: CodIs<c, w, k2, K2>,
    eK: {K == Bk.Term.All{Mg.Quan.of(r), Ev.Term.subst(B, es, 1n), Th.Term.at_pair(Mg.Quan.of(q), K2)} : Bk.Term}}
  CodIs.snd{
    q: U32, x: U32, k2: Ch.Cod, X: Bk.Term, K2: Bk.Term, ek: {k == Ch.Cod.snd{q, x, k2} : Ch.Cod},
    hq: IsQuan(q), px: St.Is(c, w, x, X), tx: Sl.Tight(X), pk: CodIs<c, w, k2, K2>,
    eK: {K == Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}}

# y stands for the type Y
type ExIs<-c: St.Ctx, -w: Mg.Rows, -y: Ch.Ex, -Y: Bk.Term> is Data:
  ExIs.ty{
    t: U32, e: List<&2, U32>, T: Bk.Term, es: List<&2, Bk.Term>, ey: {y == Ch.Ex.ty{t, e} : Ch.Ex},
    pt: St.Is(c, w, t, T), pe: Su.Env(c, w, e, es), cv: Su.Covers(T, es), eY: {Y == Ev.Term.subst(T, es, 0n) : Bk.Term}}
  ExIs.fun{
    q: U32, d: U32, e: List<&2, U32>, k: Ch.Cod, D: Bk.Term, es: List<&2, Bk.Term>, K: Bk.Term, ey: {y == Ch.Ex.fun{q, d, e, k} : Ch.Ex},
    hq: IsQuan(q), pd: St.Is(c, w, d, D), pe: Su.Env(c, w, e, es), cv: Su.Covers(D, es), pk: CodIs<c, w, k, K>,
    eY: {Y == Bk.Term.All{Mg.Quan.of(q), Ev.Term.subst(D, es, 0n), K} : Bk.Term}}

# Contexts
# --------

# the cells of the variables: the number v stands for the term X, and t with e for the type T
type TyIs<-c: St.Ctx, -w: Mg.Rows, -y: Ch.Ty, -x: FT.Cell> is Data:
  TyIs{
    v: U32, t: U32, e: List<&2, U32>, X: Bk.Term, T: Bk.Term, es: List<&2, Bk.Term>, ey: {y == Ch.Ty{v, t, e} : Ch.Ty},
    pv: St.Is(c, w, v, X), tv: Sl.Tight(X), pt: St.Is(c, w, t, T), pe: Su.Env(c, w, e, es), cv: Su.Covers(T, es),
    ex: {x == FT.Cell{X, Ev.Term.subst(T, es, 0n)} : FT.Cell}}

def Tys(-c: St.Ctx, -w: Mg.Rows, ts: List<&2, Ch.Ty>, cs: FT.Cells()) -> Data:
  match ts cs:
    case Nil{} Nil{}:
      Unit
    case Con{y, rest} Con{x, more}:
      Su.Both<TyIs<c, w, y, x>, Tys(c, w, rest, more)>
    case _ _:
      Empty

# the values of the indexes: the terms of the last cells
def Vals(xs: List<&2, Bk.Term>, cs: FT.Cells()) -> Data:
  match xs cs:
    case Nil{} _:
      Unit
    case Con{X, rest} Con{x, more}:
      Su.Both<{X == FT.Cell.x(Some{x}) : Bk.Term}, Vals(rest, more)>
    case _ _:
      Empty

type CxIs<-c: St.Ctx, -w: Mg.Rows, -x: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>> is Data:
  CxIs{
    l: U32, vs: List<&2, U32>, ts: List<&2, Ch.Ty>, ex: {x == Ch.Cx{l, vs, ts} : Ch.Cx}, nl: {U32.to_nat(l) == FT.Cells.len(cs) : Nat},
    pv: Su.Env(c, w, vs, xs), pr: Vals(xs, cs), pt: Tys(c, w, ts, cs)}

# Later
# -----

def cod_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -k: Ch.Cod, -K: Bk.Term, p: CodIs<c, w, k, K>) -> CodIs<c, w2, k, K>:
  match p:
    case CodIs.at{+named, +p, +e, +P, +es, ek, pp, pe, cv, nm, eK}:
      CodIs.at{named, p, e, P, es, ek, Sl.is_later(c, w, m, w2, m2, a, p, P, pp), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv, nm, eK}
    case CodIs.fst{+q, +r, +b, +e, +k2, +B, +es, +K2, ek, hq, hr, pb, pe, cv, pk, eK}:
      CodIs.fst{
        q, r, b, e, k2, B, es, K2, ek, hq, hr, Sl.is_later(c, w, m, w2, m2, a, b, B, pb), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv,
        cod_later(c, w, m, w2, m2, a, k2, K2, pk), eK}
    case CodIs.snd{+q, +x, +k2, +X, +K2, ek, hq, px, tx, pk, eK}:
      CodIs.snd{q, x, k2, X, K2, ek, hq, Sl.is_later(c, w, m, w2, m2, a, x, X, px), tx, cod_later(c, w, m, w2, m2, a, k2, K2, pk), eK}

def ex_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -y: Ch.Ex, -Y: Bk.Term, p: ExIs<c, w, y, Y>) -> ExIs<c, w2, y, Y>:
  match p:
    case ExIs.ty{+t, +e, +T, +es, ey, pt, pe, cv, eY}:
      ExIs.ty{t, e, T, es, ey, Sl.is_later(c, w, m, w2, m2, a, t, T, pt), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv, eY}
    case ExIs.fun{+q, +d, +e, +k, +D, +es, +K, ey, hq, pd, pe, cv, pk, eY}:
      ExIs.fun{
        q, d, e, k, D, es, K, ey, hq, Sl.is_later(c, w, m, w2, m2, a, d, D, pd), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv,
        cod_later(c, w, m, w2, m2, a, k, K, pk), eY}

def tys_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, ts: List<&2, Ch.Ty>, cs: FT.Cells(), p: Tys(c, w, ts, cs)) -> Tys(c, w2, ts, cs):
  match ts cs p:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} p:
      p
    case Con{_, _} Nil{} p:
      p
    case Con{y, rest} Con{x, more} Su.Both{TyIs{+v, +t, +e, +X, +T, +es, ey, pv, tv, pt, pe, cv, ex}, r}:
      Su.Both{
        TyIs{
          v, t, e, X, T, es, ey, Sl.is_later(c, w, m, w2, m2, a, v, X, pv), tv, Sl.is_later(c, w, m, w2, m2, a, t, T, pt),
          Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv, ex},
        tys_later(c, w, m, w2, m2, a, rest, more, r)}

def cx_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -x: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, p: CxIs<c, w, x, cs, xs>) -> CxIs<c, w2, x, cs, xs>:
  match p:
    case CxIs{+l, +vs, +ts, ex, nl, pv, pr, pt}:
      CxIs{l, vs, ts, ex, nl, Su.env_later(c, w, m, w2, m2, a, vs, xs, pv), pr, tys_later(c, w, m, w2, m2, a, ts, cs, pt)}

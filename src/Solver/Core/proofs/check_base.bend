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

# K, which has one index, is the type of a call by its argument. R: the meaning of the inner one
type AtIs<-c: St.Ctx, -w: Mg.Rows, -named: Bool, -p: U32, -e: List<&2, U32>, -K: Bk.Term> is Data:
  AtIs{
    P: Bk.Term, es: List<&2, Bk.Term>, pp: St.Is(c, w, p, P), pe: Su.Env(c, w, e, es), cv: Covers1(P, es),
    nm: {Bool.or(named, Mg.Term.lacks(P, 0n)) == True{} : Bool}, eK: {K == Ev.Term.subst(P, es, 1n) : Bk.Term}}

type FstIs<-c: St.Ctx, -w: Mg.Rows, -q: U32, -r: U32, -b: U32, -e: List<&2, U32>, -R: Bk.Term -> Data, -K: Bk.Term> is Data:
  FstIs{
    B: Bk.Term, es: List<&2, Bk.Term>, K2: Bk.Term, hq: IsQuan(q), hr: IsQuan(r), pb: St.Is(c, w, b, B), pe: Su.Env(c, w, e, es), cv: Covers1(B, es), pk: R(K2),
    eK: {K == Bk.Term.All{Mg.Quan.of(r), Ev.Term.subst(B, es, 1n), Th.Term.at_pair(Mg.Quan.of(q), K2)} : Bk.Term}}

type SndIs<-c: St.Ctx, -w: Mg.Rows, -q: U32, -x: U32, -R: Bk.Term -> Data, -K: Bk.Term> is Data:
  SndIs{
    X: Bk.Term, K2: Bk.Term, hq: IsQuan(q), px: St.Is(c, w, x, X), tx: Sl.Tight(X), pk: R(K2),
    eK: {K == Ev.Term.inst(Ev.Term.shift(K2, 1n, 1n), Bk.Term.Tup{Mg.Quan.of(q), Th.Term.up(X), Bk.Term.Var{0n}}) : Bk.Term}}

def CodIs(-c: St.Ctx, -w: Mg.Rows, k: Ch.Cod, -K: Bk.Term) -> Data:
  match k:
    case Ch.Cod.at{named, p, e}:
      AtIs<c, w, named, p, e, K>
    case Ch.Cod.fst{q, r, b, e, +k2}:
      FstIs<c, w, q, r, b, e, K2 => CodIs(c, w, k2, K2), K>
    case Ch.Cod.snd{q, x, +k2}:
      SndIs<c, w, q, x, K2 => CodIs(c, w, k2, K2), K>

# the term T with the values es
type Valued<-c: St.Ctx, -w: Mg.Rows, -t: U32, -e: List<&2, U32>, -R: Bk.Term> is Data:
  Valued{T: Bk.Term, es: List<&2, Bk.Term>, pt: St.Is(c, w, t, T), pe: Su.Env(c, w, e, es), cv: Su.Covers(T, es), eT: {R == Ev.Term.subst(T, es, 0n) : Bk.Term}}

type FunIs<-c: St.Ctx, -w: Mg.Rows, -q: U32, -d: U32, -e: List<&2, U32>, -k: Ch.Cod, -Y: Bk.Term> is Data:
  FunIs{D: Bk.Term, K: Bk.Term, hq: IsQuan(q), pd: Valued<c, w, d, e, D>, pk: CodIs(c, w, k, K), eY: {Y == Bk.Term.All{Mg.Quan.of(q), D, K} : Bk.Term}}

# y stands for the type Y
def ExIs(-c: St.Ctx, -w: Mg.Rows, y: Ch.Ex, -Y: Bk.Term) -> Data:
  match y:
    case Ch.Ex.ty{t, e}:
      Valued<c, w, t, e, Y>
    case Ch.Ex.fun{q, d, e, k}:
      FunIs<c, w, q, d, e, k, Y>

# Contexts
# --------

# the variable of a cell: the number v stands for its term, and t with e for its type
type TyOf<-c: St.Ctx, -w: Mg.Rows, -v: U32, -t: U32, -e: List<&2, U32>, -X: Bk.Term, -T: Bk.Term> is Data:
  TyOf{pv: St.Is(c, w, v, X), tv: Sl.Tight(X), pt: Valued<c, w, t, e, T>}

def TyIs(-c: St.Ctx, -w: Mg.Rows, y: Ch.Ty, x: FT.Cell) -> Data:
  match y x:
    case Ch.Ty{v, t, e} FT.Cell{X, T}:
      TyOf<c, w, v, t, e, X, T>

def Tys(-c: St.Ctx, -w: Mg.Rows, ts: List<&2, Ch.Ty>, cs: FT.Cells()) -> Data:
  match ts cs:
    case Nil{} Nil{}:
      Unit
    case Con{y, rest} Con{x, more}:
      Su.Both<TyIs(c, w, y, x), Tys(c, w, rest, more)>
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

type CxOf<-c: St.Ctx, -w: Mg.Rows, -l: U32, -vs: List<&2, U32>, -ts: List<&2, Ch.Ty>, -cs: FT.Cells(), -xs: List<&2, Bk.Term>> is Data:
  CxOf{nl: {U32.to_nat(l) == FT.Cells.len(cs) : Nat}, pv: Su.Env(c, w, vs, xs), pr: Vals(xs, cs), pt: Tys(c, w, ts, cs)}

def CxIs(-c: St.Ctx, -w: Mg.Rows, x: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>) -> Data:
  match x:
    case Ch.Cx{l, vs, ts}:
      CxOf<c, w, l, vs, ts, cs, xs>

# Later
# -----

def valued_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, +t: U32, +e: List<&2, U32>, -R: Bk.Term, p: Valued<c, w, t, e, R>) -> Valued<c, w2, t, e, R>:
  match p:
    case Valued{+T, +es, pt, pe, cv, eT}:
      Valued{T, es, Sl.is_later(c, w, m, w2, m2, a, t, T, pt), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv, eT}

def cod_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, k: Ch.Cod, -K: Bk.Term, p: CodIs(c, w, k, K)) -> CodIs(c, w2, k, K):
  match k p:
    case Ch.Cod.at{named, +q, +e} AtIs{+P, +es, pp, pe, cv, nm, eK}:
      AtIs{P, es, Sl.is_later(c, w, m, w2, m2, a, q, P, pp), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv, nm, eK}
    case Ch.Cod.fst{q, r, +b, +e, +k2} FstIs{+B, +es, +K2, hq, hr, pb, pe, cv, pk, eK}:
      FstIs{
        B, es, K2, hq, hr, Sl.is_later(c, w, m, w2, m2, a, b, B, pb), Su.env_later(c, w, m, w2, m2, a, e, es, pe), cv,
        cod_later(c, w, m, w2, m2, a, k2, K2, pk), eK}
    case Ch.Cod.snd{q, +x, +k2} SndIs{+X, +K2, hq, px, tx, pk, eK}:
      SndIs{X, K2, hq, Sl.is_later(c, w, m, w2, m2, a, x, X, px), tx, cod_later(c, w, m, w2, m2, a, k2, K2, pk), eK}

def ex_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, y: Ch.Ex, -Y: Bk.Term, p: ExIs(c, w, y, Y)) -> ExIs(c, w2, y, Y):
  match y p:
    case Ch.Ex.ty{+t, +e} p:
      valued_later(c, w, m, w2, m2, a, t, e, Y, p)
    case Ch.Ex.fun{q, +d, +e, +k} FunIs{+D, +K, hq, pd, pk, eY}:
      FunIs{D, K, hq, valued_later(c, w, m, w2, m2, a, d, e, D, pd), cod_later(c, w, m, w2, m2, a, k, K, pk), eY}

def ty_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, y: Ch.Ty, x: FT.Cell, p: TyIs(c, w, y, x)) -> TyIs(c, w2, y, x):
  match y x p:
    case Ch.Ty{+v, +t, +e} FT.Cell{+X, +T} TyOf{pv, tv, pt}:
      TyOf{Sl.is_later(c, w, m, w2, m2, a, v, X, pv), tv, valued_later(c, w, m, w2, m2, a, t, e, T, pt)}

def tys_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, ts: List<&2, Ch.Ty>, cs: FT.Cells(), p: Tys(c, w, ts, cs)) -> Tys(c, w2, ts, cs):
  match ts cs p:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} p:
      p
    case Con{_, _} Nil{} p:
      p
    case Con{y, rest} Con{x, more} Su.Both{p, r}:
      Su.Both{ty_later(c, w, m, w2, m2, a, y, x, p), tys_later(c, w, m, w2, m2, a, rest, more, r)}

def cx_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, x: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, p: CxIs(c, w, x, cs, xs)) -> CxIs(c, w2, x, cs, xs):
  match x p:
    case Ch.Cx{l, +vs, +ts} CxOf{nl, pv, pr, pt}:
      CxOf{nl, Su.env_later(c, w, m, w2, m2, a, vs, xs, pv), pr, tys_later(c, w, m, w2, m2, a, ts, cs, pt)}

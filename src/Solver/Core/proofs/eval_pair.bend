import Base
import ../../../Book/impl.bend as Bk
import ../store.bend as S
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval_job.bend as J
import ./eval_need.bend as Ne
import ./eval_rest.bend as Re
import ../../../Shared/proofs/bools.bend as Bo

# Labels and pairs that a rule makes
# ==================================

def lab_is(-c: St.Ctx, -w: Mg.Rows, +k: U32, -n: Mg.Name, e: {Mg.Names.get(St.Ctx.N(c), k) == n : Mg.Name}, h: Bo.True(Mg.Names.has(St.Ctx.N(c), k)), h2: Bo.True(U32.is_lt(k, 16777216))) -> St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{n}):
  %e : St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{_})
  Sl.is_lab(c, w, k, h, h2)

# A pair whose parts are X and Y, while there are steps
# -----------------------------------------------------

def pair_same(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +A: Bk.Term, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term, -r: S.St & U32, qa: St.May<m, {A == X : Bk.Term}>, qb: St.May<m, {B == Y : Bk.Term}>, tt: Sl.Tight(K.Kt.pair(A, B)), g: Sl.made(c, w, m, r, K.Kt.pair(A, B))
) -> J.Gives(c, w, m, K.Kt.pair(X, Y), r):
  match g:
    case St.Ran{w2, m2, t, +Z, e, ok, +la, pt, ol, kd, qz}:
      St.Ran{w2, m2, t, Z, e, ok, la, pt, ol, Ne.made_tight(Z, K.Kt.pair(A, B), kd, tt),
        J.may_both(m2, {A == X : Bk.Term}, {Z == K.Kt.pair(A, Y) : Bk.Term}, {Z == K.Kt.pair(X, Y) : Bk.Term}, Sl.may_later(w, m, w2, m2, {A == X : Bk.Term}, la, qa),
          J.may_both(m2, {B == Y : Bk.Term}, {Z == K.Kt.pair(A, B) : Bk.Term}, {Z == K.Kt.pair(A, Y) : Bk.Term}, Sl.may_later(w, m, w2, m2, {B == Y : Bk.Term}, la, qb), qz,
            b => z => (%b : {Z == K.Kt.pair(A, _) : Bk.Term}; z)),
          a => z => (%a : {Z == K.Kt.pair(_, Y) : Bk.Term}; z))}

def pair(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term,
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), ta: Sl.Tight(A), tb: Sl.Tight(B), qa: St.May<m, {A == X : Bk.Term}>, qb: St.May<m, {B == Y : Bk.Term}>
) -> J.Gives(c, w, m, K.Kt.pair(X, Y), S.Mk.tup(St.st(m), 1, a, b)):
  pair_same(c, w, m, A, B, X, Y, S.Mk.tup(St.st(m), 1, a, b), qa, qb, Re.tight_two(Mg.Term.loose(A), Mg.Term.loose(B), ta, tb),
    Sl.mk_tup(c, w, m, ok, 1, a, b, A, B, {==}, pa, pb, J.older(c, a, hc), J.older(c, b, hc)))

def yes(-m: St.M, -A: Bk.Term) -> St.May<m, {A == A : Bk.Term}>:
  St.May.yes{{==}}

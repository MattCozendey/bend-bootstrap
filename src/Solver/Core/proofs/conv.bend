import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_run.bend as Cr
import ./conv_fit.bend as Cf
import ../../../Shared/proofs/bools.bend as Bo

# The laws of conversion and fitting
# ==================================
#
# l is a level that no free variable of the terms has. A free variable is a Ref that no def has: so what
# converts with one converts with an index in its place, and under a binder. What an evaluation gave has no such
# variable only while there are steps.

def conv(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), ta: Sl.Tight(A), tb: Sl.Tight(B),
  la: St.May<m, Bo.True(Mg.Term.below(A, U32.to_nat(l)))>, lb: St.May<m, Bo.True(Mg.Term.below(B, U32.to_nat(l)))>
) -> St.Said<c, w, m, Cv.Conv.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>:
  Cr.conv_of(c, w, m, ok, hc, ba, l, a, b, A, B, Ca.One{pa, ta, la}, Ca.One{pb, tb, lb})

# u fits t
def fits(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +A: Bk.Term, +B: Bk.Term,
  pu: St.Is(c, w, u, A), pt: St.Is(c, w, t, B), tu: Sl.Tight(A), tt: Sl.Tight(B),
  lu: St.May<m, Bo.True(Mg.Term.below(A, U32.to_nat(l)))>, lt: St.May<m, Bo.True(Mg.Term.below(B, U32.to_nat(l)))>
) -> St.Said<c, w, m, Cv.Fits.of(St.st(m), l, u, t), TD.FitsD<St.Ctx.ds(c), A, B>>:
  Cf.fits_of(c, w, m, ok, hc, ba, l, u, t, A, B, Ca.One{pu, tu, lu}, Ca.One{pt, tt, lt})
